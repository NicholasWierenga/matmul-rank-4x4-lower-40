module

public import Puncturing
public import PlaneWords

@[expose] public section

/-! A nonzero projected symmetric family cannot vanish on a plane.
The punctured two-direction count would require three missing labels,
while the endpoint of the complementary count requires none. -/
namespace Rank38
open Projection44 Matrix Module MMRank
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

omit [Fintype I] in
theorem singular_sum (A : Test K) (B : Chart K) (x η : V K)
    (hη : η ≠ 0) (u : P3 K) (hu : u ≠ 0) (hz : u ᵥ* B = 0)
    (c : K) (hc : c ≠ 0) (M : M4 K)
    (he : c • M = A*B + vecMulVec η x) : ¬Function.Injective M.mulVecLin := by
  intro hi
  have hk : B.vecMulLinear.ker ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨u,hz,hu⟩
  have hpos := Submodule.one_le_finrank_iff.mpr hk
  have hd := B.vecMulLinear.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hb : finrank K B.mulVecLin.range ≤ 2 := by
    change B.rank ≤ 2
    rw [matrix_rank_eq_finrank_rowRange]
    omega
  let L := B.mulVecLin.range.map A.mulVecLin
  let H := Submodule.span K {η}
  have dim : finrank K L ≤ 2 := (Submodule.finrank_map_le _ _).trans hb
  have hH : finrank K H = 1 := finrank_span_singleton hη
  have sub : M.mulVecLin.range ≤ L ⊔ H := by
    rintro _ ⟨s,rfl⟩
    apply (Submodule.smul_mem_iff _ hc).mp
    rw [mulVecLin_apply,← smul_mulVec,he,add_mulVec,← mulVec_mulVec,
      vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,_,
      H.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)),rfl⟩
  have hl := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hl
  have sum := Submodule.finrank_sup_add_finrank_inf_eq L H
  rw [hH] at sum
  omega

variable (a : Square K I) (η : V K) (J : Chart K) (d : D3 a η J)

theorem read_single (x : P3 K) (i : I) [DecidableEq I] :
    readV a (word a η J x * Pi.single i 1) = word a η J x i • a.V i := by
  simp [readV,Fintype.linearCombination_apply,Pi.single_apply]

theorem unit_fiber (hη : η ≠ 0) (reg : regular a η) (u : P3 K) (hu : u ≠ 0)
    (hz : raw a η J d u = 0) (h1 : (1 : I → K) ∈ M3 a η J)
    (i : I) [DecidableEq I] (A : Test K) (C : M4 K)
    (he : extraTest a η J d A + a.toCoefficients.gamma C = Pi.single i 1) :
    C ∈ projectedFiber a η J d := by
  obtain ⟨t,ht⟩ := h1
  have ht0 : word a η J t i ≠ 0 := by rw [ht,Pi.one_apply]; exact one_ne_zero
  have h0 : u ᵥ* raw a η J d t = 0 := by
    change u ᵥ* (J * first a η J d t) = 0
    rw [← vecMul_vecMul,reciprocity a η J hη,vecMul_vecMul,
      show J * first a η J d u = 0 from hz,vecMul_zero]
  have neq : η ∉ (a.V i).mulVecLin.range := by
    intro hi
    have eq := read_single a η J t i
    rw [← he,mul_add,map_add,extra_read,test_read] at eq
    exact singular_sum A (raw a η J d t) _ η hη u hu h0 _ ht0 _ eq.symm (reg i hi)
  obtain ⟨φ,hφ,hsub⟩ := Submodule.exists_le_ker_of_notMem neq
  obtain ⟨z,hz'⟩ := (dotProductEquiv K (Fin 4)).surjective φ
  have zphi (x : V K) : z ⬝ᵥ x = φ x := DFunLike.congr_fun hz' x
  have zkill : z ᵥ* a.V i = 0 := by
    funext j
    have h : z ⬝ᵥ (a.V i *ᵥ (Pi.single j 1)) = 0 := (zphi _).trans
      (hsub (show a.V i *ᵥ (Pi.single j 1) ∈ (a.V i).mulVecLin.range from ⟨_,rfl⟩))
    rwa [dotProduct_mulVec,dotProduct_single,mul_one] at h
  apply projected_identity a η J d hη A C ((φ η)⁻¹ • z)
  · rw [smul_dotProduct,zphi,smul_eq_mul,inv_mul_cancel₀ hφ]
  intro x
  rw [he,read_single,smul_vecMul,vecMul_smul,zkill,smul_zero,smul_zero]

theorem no_unit (f : V K) (hf : J *ᵥ f = 0) (hw : ∀ i, a.W i *ᵥ f ≠ 0)
    (hsub : (projectedFiber a η J d).map a.toCoefficients.gamma ≤ (extraTest a η J d).range)
    (i : I) [DecidableEq I] : Pi.single i 1 ∉ (extraTest a η J d).range := by
  have hfull (j : I) : d.val j ≠ 0 := by
    obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ (hw j)
    have mem : vecMulVec f s ∈ projectedFiber a η J d := by
      change J * vecMulVec f s ∈ (raw a η J d).range
      rw [mul_vecMulVec,hf,zero_vecMulVec]
      exact Submodule.zero_mem _
    obtain ⟨X,hX⟩ := hsub (Submodule.mem_map_of_mem mem)
    intro hz
    have he := congrFun hX j
    change d.val j * a.toCoefficients.alpha (X*J) j = trace (a.W j * vecMulVec f s) at he
    rw [hz,zero_mul,mul_vecMulVec,trace_vecMulVec] at he
    simp [hs,dotProduct_comm (a.W j *ᵥ f) s] at he
  rintro ⟨X,hX⟩
  have nz : X*J ≠ 0 := by
    intro hz
    have he := congrFun hX i
    change d.val i * a.toCoefficients.alpha (X*J) i = (Pi.single i 1 : I → K) i at he
    simp [hz] at he
  have test : X*J ∈ a.rotate.toCoefficients.supportedTests {i} := by
    rw [Coefficients.mem_supportedTests]
    intro j hj
    have he := congrFun hX j
    change d.val j * a.toCoefficients.alpha (X*J) j = (Pi.single i 1 : I → K) j at he
    rw [Pi.single_eq_of_ne (show j ≠ i from hj)] at he
    exact (mul_eq_zero.mp he).resolve_left (hfull j)
  have low := test_support_size _ _ _ test nz
  rw [Set.ncard_singleton] at low
  contradiction

theorem nonvanishing [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 37) (hd : d ≠ 0)
    (u v : P3 K) (ind : Independent u v) (hu : raw a η J d u = 0)
    (hv : raw a η J d v = 0) : False := by
  classical
  have hdim := extra_dim a η J d R f rd hr hd u ind.nx hu
  have ho := extra_orth a η J d u v hu hv
  have hsup := Submodule.finrank_mono ho
  rw [finrank_coordinateOrthogonal,hr] at hsup
  have hle := intersection_bound a η J d rd.core.hη
  have hk := (Submodule.finrank_map_le a.toCoefficients.gamma (projectedFiber a η J d)).trans
    (fiber_bound a η J d R rd.core.hR u v ind hu hv)
  have hlo := Submodule.finrank_mono hle
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at hs
  change finrank K (sumSpace a η J d) +
    finrank K ↥((extraTest a η J d).range ⊓ a.toCoefficients.gamma.range :
      Submodule K (I → K)) = 12+4*4 at hs
  have ha : finrank K (A2 a η J u v) ≤ 14 := by omega
  obtain ⟨eq,missing⟩ := omission_bound a η J u v R f rd hr ind ha
  have eq1 : sumSpace a η J d = coordinateOrthogonal (A2 a η J u v) := by
    apply Submodule.eq_of_le_of_finrank_le ho
    rw [finrank_coordinateOrthogonal,hr]
    omega
  have eq2 : (extraTest a η J d).range ⊓ a.toCoefficients.gamma.range =
      (projectedFiber a η J d).map a.toCoefficients.gamma := by
    apply Submodule.eq_of_le_of_finrank_le hle
    omega
  have fiber : (projectedFiber a η J d).map a.toCoefficients.gamma ≤
      (extraTest a η J d).range := eq2.symm.le.trans inf_le_left
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by rw [missing]; decide)
  have mem : Pi.single i 1 ∈ sumSpace a η J d := by
    rw [eq1]
    have sub : A2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x hx y _
      have hl : M2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl|h
        · exact hi.1
        · rw [Set.mem_singleton_iff.mp h]; exact hi.2
      change x i * y i = 0
      rw [show x i = 0 from hl hx,zero_mul]
    intro y hy
    change y ⬝ᵥ (Pi.single i 1) = 0
    rw [dotProduct_single,mul_one]
    exact sub hy
  obtain ⟨_,⟨A,rfl⟩,_,⟨C,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  have hc := unit_fiber a η J d rd.core.hη rd.core.hreg u ind.nx hu rd.core.h1 i A C he
  apply no_unit a η J d f rd.hf rd.hw fiber i
  rw [← he]
  exact Submodule.add_mem _ ⟨A,rfl⟩ (fiber ⟨C,hc,rfl⟩)

end
end Rank38
