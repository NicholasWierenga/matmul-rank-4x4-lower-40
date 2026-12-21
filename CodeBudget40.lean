module

public import FixedCode40
public import FixedRowSpace40

@[expose] public section

/-! The projection onto tests killing the common row space accounts
for dimensions beyond the separable part of the chart. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem read_tests (z : V K) (u : P3 K) (x : I → K) :
    u ᵥ* readChart z (tests a η J x) = z ᵥ* Rank38.onRow u (tests a η J x) := by
  let C := contraction a η J
  have eq : tests a η J x = ∑ i, x i • C i := Fintype.linearCombination_apply _ _ _
  rw [eq,map_sum,map_sum,vecMul_sum,vecMul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold C
  rw [map_smul,map_smul,vecMul_smul,vecMul_smul,read_generator,Rank38.contraction_row,
    vecMul_smul,vecMul_vecMulVec,value,← dotProduct_mulVec]

theorem orth_fixed (hn : η ≠ 0) (S : Submodule K (V K))
    (rows : ∀ C ∈ projected a η J, ∀ v, v ᵥ* C ∈ S) :
    (carried η (projected a η J)).comap (tests a η J) ≤
      coordinateOrthogonal (M3 a η J * fixedCode a η S) := by
  intro x hx
  change M3 a η J * fixedCode a η S ≤ ((dotProductBilin K K).flip x).ker
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,rfl⟩ _ ⟨B,hB,rfl⟩
  let A := Rank38.onRow u (tests a η J x)
  have off (z : V K) (hz : z ∈ coordinateHyperplane η) : z ᵥ* (A*B) = 0 := by
    have mem := rows _ (carried_read _ hx z hz) u
    rw [read_tests] at mem
    rw [← vecMul_vecMul]
    exact (Submodule.mem_iInf _).mp hB.2 ⟨_,mem⟩
  obtain ⟨w,hw⟩ := lines_only _ off
  change vecMulVec η w = A * B at hw
  have zero : B *ᵥ η = 0 := by
    funext i
    have e : (Pi.single i 1 ᵥ* B) ⬝ᵥ η = 0 :=
      (dotProduct_comm _ _).trans ((mem_matricesInto _ _).mp hB.1 ⟨Pi.single i 1,rfl⟩)
    rwa [← dotProduct_mulVec,single_dotProduct,one_mul] at e
  have van := congrArg (fun M => M *ᵥ η) hw
  rw [vecMulVec_mulVec,op_smul_eq_smul,← mulVec_mulVec,zero,mulVec_zero] at van
  have tr : trace (A * B) = 0 := by
    rw [← hw,trace_vecMulVec,dotProduct_comm]
    exact (smul_eq_zero.mp van).resolve_right hn
  have e : A = ∑ i, (x i * word a η J u i) • a.V i := by
    apply Rank38.matrix_ext
    intro v
    unfold A
    rw [Rank38.onRow_apply,tests_eval]
  rw [e,Matrix.sum_mul,trace_sum] at tr
  change (word a η J u * a.toCoefficients.beta B) ⬝ᵥ x = 0
  simpa only [dotProduct,Pi.mul_apply,Coefficients.beta,traceCoordinates,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using tr

theorem product_space (R : Test K) (fr : Frame a η J R)
    (S : Submodule K (V K)) (rows : ∀ C ∈ projected a η J, ∀ v, v ᵥ* C ∈ S) :
    3 * finrank K (projected a η J) + finrank K (M3 a η J * fixedCode a η S) ≤
      finrank K (M3 a η J * B0 a η) := by
  let T := carried η (projected a η J)
  let F := tests a η J
  have low := carried_lower fr (projected a η J) (all_directions a η J fr.hη)
  have hi := Submodule.finrank_mono (orth_fixed a η J fr.hη S rows)
  rw [finrank_coordinateOrthogonal] at hi
  have grow := chart_upper a η J fr.hη
  have top := Submodule.finrank_le (M3 a η J * fixedCode a η S)
  rw [Module.finrank_fintype_fun_eq_card] at top
  have ker := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Rank38.PhysMap K) F
  have im : F.range = restricted a η J := tests_range _ _ _
  rw [im,Module.finrank_fintype_fun_eq_card] at ker
  have sub : F.ker ≤ T.comap F := by
    intro x hx
    rw [Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact T.zero_mem
  have split := count_kernel (X:=I → K) (Z:=Rank38.PhysMap K) F (T.comap F)
  rw [Submodule.map_comap_eq,im,inf_eq_right.mpr sub] at split
  change finrank K (T.comap F) ≤ _ at hi
  change 12 + 3 * finrank K (projected a η J) ≤ finrank K ↥(restricted a η J ⊓ T : Submodule K _) at low
  have first := (Nat.add_le_add_right low (finrank K F.ker)).trans (split.le.trans hi)
  have last := ker.symm.le.trans (Nat.add_le_add_right grow (finrank K F.ker))
  omega

end
end Length39.Small

#print axioms Length39.Small.product_space
