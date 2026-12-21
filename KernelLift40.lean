module

public import MovingChart40
public import CompressedChart40

@[expose] public section

/-! A moving chart with a six-dimensional separable family and only
two additional dimensions cannot lose any further kernel direction. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

omit [Fintype I] in
theorem lines_only (A : M4 K) (off : ∀ z ∈ coordinateHyperplane η, z ᵥ* A = 0) :
    A ∈ (vecMulVecBilin K K η : V K →ₗ[K] M4 K).range := by
  have col (i : Fin 4) : ∃ t : K, t • η = A *ᵥ Pi.single i 1 := by
    apply Submodule.mem_span_singleton.mp
    rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
    intro z hz
    have h : z ∈ coordinateHyperplane η := hz _ (Submodule.subset_span (Set.mem_singleton _))
    change z ⬝ᵥ (A *ᵥ Pi.single i 1) = 0
    rw [dotProduct_mulVec,off z h,zero_dotProduct]
  choose s hs using col
  refine ⟨s,?_⟩
  change vecMulVec η s = A
  ext i j
  simpa [vecMulVec_apply,mul_comm] using congrFun (hs j) i

omit [Fintype I] in
theorem one_more_row (hf : J *ᵥ f = 0) (hR : J*R = 1) (r : V K) (hr : r ⬝ᵥ f = 1)
    (Q : Full.PhysMap K) (off : restrictMap J Q = 0) (zero : Full.onRow r Q = 0) :
    Q = 0 := by
  have fn : f ≠ 0 := fun h => zero_ne_one (by rw [h,dotProduct_zero] at hr;exact hr)
  have all (x u : V K) : Q (vecMulVec x u) = 0 := by
    let c := u ⬝ᵥ f
    have mem : u - c • r ∈ J.vecMulLinear.range := by
      rw [chart_image f fn J R hR hf]
      change f ⬝ᵥ (u-c • r) = 0
      rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,hr,smul_eq_mul,mul_one,sub_self]
    obtain ⟨v,hv⟩ := mem
    have van : Q (vecMulVec x (u - c • r)) = 0 := by
      rw [← hv,vecMulLinear_apply,← vecMulVec_mul]
      exact DFunLike.congr_fun off (vecMulVec x v)
    have rvan : Q (vecMulVec x r) = 0 := by rw [← Full.onRow_apply,zero,zero_mulVec]
    rwa [vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,rvan,smul_zero,sub_zero] at van
  apply LinearMap.ext
  intro X
  change Q X = 0
  induction X using Matrix.induction_on with
  | h_add X Y hX hY => rw [map_add,hX,hY,add_zero]
  | h_std_basis i j c =>
    rw [show Matrix.single i j c = c • Matrix.single i j (1 : K) by simp,
      Matrix.single_eq_single_vecMulVec_single,map_smul,all,smul_zero]

theorem six_fills (fr : Frame a η J R) (H : Submodule K (Chart K))
    (dh : finrank K H = 6) (into : ∀ C ∈ H, ∀ θ : V K,
      separableMap matrixTracePairing θ C ∈ restricted a η J)
    (cap : finrank K (restricted a η J) ≤ 32) : fills H := by
  intro u un
  have lo : 8 + 3 * finrank K ((Rank38.rowEval u).domRestrict H).ker ≤
      finrank K (Rank38.vanished a η J u) := by
    apply Rank38.row_sep_lower η u _ _ fr.hη
    · intro C h
      refine ⟨all_separated a η J R fr.hR C,LinearMap.mem_ker.mpr ?_⟩
      rw [Rank38.sep_row,h,vecMulVec_zero]
    · intro C hc h θ
      refine ⟨into C hc θ,LinearMap.mem_ker.mpr ?_⟩
      rw [Rank38.sep_row,h,vecMulVec_zero]
  let F := (Rank38.rowEval u).domRestrict H
  have count := Rank38.row_dimension a η J R fr u un
  have tot := F.finrank_range_add_finrank_ker
  have size := F.range.finrank_le
  have top : F.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show finrank K (V K) = 4 by simp [V]] at size ⊢
    change 8 + 3 * finrank K F.ker ≤ _ at lo
    omega
  intro y
  obtain ⟨C,hC⟩ := LinearMap.range_eq_top.mp top y
  exact ⟨C.val,C.property,hC⟩

theorem kernel_four [IsAlgClosed K] (fr : Frame a η J R)
    (hf : J *ᵥ f = 0) (fn : f ≠ 0) (mx : MaxChart a η J) (thin : Thin a η)
    (H : Submodule K (Chart K)) (dh : finrank K H = 6)
    (into : ∀ C ∈ H, ∀ θ : V K, separableMap matrixTracePairing θ C ∈ restricted a η J)
    (cap : finrank K (restricted a η J) ≤ 32) :
    finrank K (chartMap a η J).ker ≤ 4 := by
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ fn
  let D := (chartMap a η J).ker
  let ev : D →ₗ[K] M4 K := (Full.onRow r).comp ((Full.space a η).subtype.comp D.subtype)
  have inj : Function.Injective ev := by
    intro x y h
    have sub : restrictMap J (x.val.val - y.val.val) = 0 := by
      rw [map_sub,show restrictMap J x.val.val = 0 from x.property,
        show restrictMap J y.val.val = 0 from y.property,sub_self]
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (one_more_row hf fr.hR r hr _ sub
      (by rw [map_sub];exact sub_eq_zero.mpr h))))
  have sub : ev.range ≤ (vecMulVecBilin K K η : V K →ₗ[K] M4 K).range := by
    rintro _ ⟨x,rfl⟩
    apply lines_only
    let Q := x.val.val
    let L : P3 K →ₗ[K] Rank38.PhysMap K :=
      { toFun := fun l => restrictMap (vecMulVec l r) Q
        map_add' := by
          intro l m
          apply LinearMap.ext
          intro X
          change Q (X*vecMulVec (l+m) r) = Q (X*vecMulVec l r) + Q (X*vecMulVec m r)
          rw [add_vecMulVec,Matrix.mul_add,map_add]
        map_smul' := by
          intro c l
          apply LinearMap.ext
          intro X
          change Q (X*vecMulVec (c • l) r) = c • Q (X*vecMulVec l r)
          rw [smul_vecMulVec,Matrix.mul_smul,map_smul] }
    have land (l : P3 K) : L l ∈ restricted a η J :=
      mx.moves Q x.val.property x.property (vecMulVec l r)
    exact no_motion fr thin H dh (six_fills fr H dh into cap) into cap L land
      (Full.onRow r Q) (fun l z => read_move z r Q l)
  have dim := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at dim
  exact dim.trans (LinearMap.finrank_range_le _ |>.trans_eq (by simp))

end
end Length39.Small

#print axioms Length39.Small.kernel_four

