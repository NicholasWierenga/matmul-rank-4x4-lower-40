module

public import SymmetryCap40

@[expose] public section

/-! On a length-39 chart with four second words, three projected column maps force at most four first words. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


open Length39.Small
variable {I : Type*} [Fintype I] {a : Square K I} {η f : V K}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}

local instance (a : Square K I) (η f : V K) : AddCommGroup (projectedMaps a η f) :=
  Submodule.addCommGroup (R:=K) _

variable {S : Set (V K)}

theorem four_three [CharZero K] [IsAlgClosed K] (A : FieldData a η S)
    (rect : RectBound K 3 33) (hf : f ∈ S)
    (rd : Ready (a.rescale c) η J Q f) (ht : finrank K (projectedMaps a η f) = 3) :
    finrank K (D3 (a.rescale c) η J) ≤ 4 := by
  have fn := (A.data.win.center _ hf).1
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro u
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  have cover : Function.Surjective P := by
    intro x
    have mem : x.val ∈ J.vecMulLinear.range := by
      rw [chart_image _ fn _ _ rd.core.hR rd.hf]
      exact x.property
    obtain ⟨v,hv⟩ := mem
    exact ⟨v,Subtype.ext hv⟩
  let T : projectedMaps a η f →ₗ[K] P3 K →ₗ[K] V K :=
    { toFun := fun G => G.val.comp P
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have ok : AllRows T (a.rescale c) η J :=
    fun h => balances fn rd P (fun _ => rfl) h.val h.property
  have tri : Triple T := by
    refine ⟨ht,?_,?_⟩
    · intro x y e
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      obtain ⟨u,rfl⟩ := cover z
      exact DFunLike.congr_fun e u
    intro u un
    have pn : P u ≠ 0 := fun e =>
      un (rows_inj J Q rd.core.hR ((congrArg Subtype.val e).trans J.vecMulLinear.map_zero.symm))
    exact A.projected_two hf _ pn
  exact cap_at_three ok tri rect rd A.data.size
    ((projected_dimension _ _ _ _ _ _ rd fn).le.trans (A.data.win.dim _ hf).le)

end
end Length39.Four.Chart

#print axioms Length39.Four.Chart.four_three
