module

public import SliceData

@[expose] public section

/-! A projected family vanishing in two independent directions produces
twelve words perpendicular to the corresponding plane products. -/
namespace Rank38
open Matrix Module MMRank Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)
variable (d : D3 a η J)

abbrev raw := (mulLeftLinearMap (Fin 4) K J).comp (first a η J d)

def extraTest := (LinearMap.mulLeft K d.val).comp
  (a.toCoefficients.alpha.comp (mulRightLinearMap (Fin 4) K J))

theorem extra_read (x : P3 K) (A : Test K) :
    readV a (word a η J x * extraTest a η J d A) = A * raw a η J d x := by
  change readV a (word a η J x * (d.val * a.toCoefficients.alpha (A*J))) =
    A * (J * first a η J d x)
  rw [← mul_assoc,← gamma_first,read_prod,Matrix.mul_assoc]

theorem test_read (x : P3 K) (C : M4 K) :
    readV a (word a η J x * a.toCoefficients.gamma C) = vecMulVec η (x ᵥ* (J*C)) := by
  rw [mul_comm,word_spec,read_prod,vecMulVec_mul,vecMul_vecMul]

theorem extra_dim [Infinite K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 37) (hd : d ≠ 0) (u : P3 K) (hu : u ≠ 0)
    (hz : raw a η J d u = 0) : finrank K (extraTest a η J d).range = 12 := by
  classical
  let G := {i | d.val i ≠ 0}
  have top : groupCore a G = ⊤ := by
    by_contra h
    have hc : first a η J d u = 0 := by
      ext i j
      let x : V K := Pi.single j (1 : K)
      let p : groupCore a G := ⟨_,columns a η J d u x⟩
      have he : J.mulVecLin.domRestrict (groupCore a G) p =
          J.mulVecLin.domRestrict (groupCore a G) 0 := by
        rw [map_zero]
        change J *ᵥ (first a η J d u *ᵥ x) = 0
        rw [mulVec_mulVec,show J*first a η J d u = 0 from hz,zero_mulVec]
      have hv : first a η J d u *ᵥ x = 0 := congrArg Subtype.val (rd.core.hs G h he)
      simpa [x] using congrFun hv i
    have hi := rows_inj J R rd.core.hR
    have he := gamma_first a η J d u
    rw [hc,map_zero] at he
    rcases projected_nozero37 a η J rd.nonzero rd.core.hη rd.core.hgen hi
      rd.core.hg rd.core.h1 hr.le _ ⟨u,rfl⟩ _ d.property he.symm with h0|h0
    · exact hu (word_injective a η J rd.core.hη hi (h0.trans (map_zero _).symm))
    · exact hd (Subtype.ext h0)
  have full : Submodule.span K (a.U '' G) = ⊤ := by
    apply top_unique
    intro T ht
    clear ht
    induction T using Matrix.induction_on with
    | h_add X Y hX hY => exact Submodule.add_mem _ hX hY
    | h_std_basis i j c =>
      have hm : Pi.single i (1 : K) ∈ groupCore a G := by rw [top]; trivial
      have he : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
      rw [he,Matrix.single_eq_single_vecMulVec_single]
      exact Submodule.smul_mem _ c (hm _)
  have inj : Function.Injective (extraTest a η J d) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have eq : X*J = 0 := eq_zero_of_weighted_trace_products a.U d.val full (X*J)
      (fun i => congrFun hX i)
    rw [← Matrix.mul_one X,← rd.core.hR,← Matrix.mul_assoc,eq,Matrix.zero_mul]
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Module.finrank_matrix]

abbrev sumSpace := (extraTest a η J d).range ⊔ a.toCoefficients.gamma.range

theorem extra_orth (u v : P3 K)
    (hu : raw a η J d u = 0) (hv : raw a η J d v = 0) :
    sumSpace a η J d ≤ coordinateOrthogonal (A2 a η J u v) := by
  apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
  rw [mul_le_iff_le_conductor]
  apply sup_le
  · rintro _ ⟨A,rfl⟩
    rw [M2,plane_mem]
    have sub : (readV a).ker ≤ coordinateOrthogonal (B0 a η) := by
      intro y hy
      apply Submodule.mem_orthogonalBilin.mpr
      rintro _ ⟨B,_,rfl⟩
      have hz := congrArg (fun X => trace (X*B)) (LinearMap.mem_ker.mp hy)
      change (∑ i, trace (a.V i * B) * y i) = 0
      simpa only [readV,Fintype.linearCombination_apply,Matrix.sum_mul,
        Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero,mul_comm] using hz
    exact ⟨sub (LinearMap.mem_ker.mpr (by rw [extra_read,hu,Matrix.mul_zero])),
      sub (LinearMap.mem_ker.mpr (by rw [extra_read,hv,Matrix.mul_zero]))⟩
  · intro z hz
    rw [mem_conductor]
    intro m hm
    exact g_orth a η J (Submodule.mul_mem_mul (plane_sub a η J u v hm) hz)

abbrev projectedFiber :=
  (raw a η J d).range.comap (mulLeftLinearMap (Fin 4) K J)

theorem fiber_bound (R : Test K) (hR : J*R=1) (u v : P3 K)
    (ind : Independent u v) (hu : raw a η J d u = 0) (hv : raw a η J d v = 0) :
    finrank K (projectedFiber a η J d) ≤ 5 := by
  have sub : plane u v ≤ (raw a η J d).ker := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|he
    · exact hu
    · rw [Set.mem_singleton_iff.mp he]; exact hv
  have cap := Submodule.finrank_mono sub
  rw [ind.plane_dim] at cap
  have hd := (raw a η J d).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at hd
  have small : finrank K (raw a η J d).range ≤ 1 :=
    Nat.le_of_add_le_add_right (b := 2) ((Nat.add_le_add_left cap _).trans hd.le)
  let g := mulLeftLinearMap (Fin 4) K J
  let T := projectedFiber a η J d
  have sur : Function.Surjective g := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
  have h := finrank_range_add_le_of_injective g T.subtype T.subtype_injective
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at h
  have hb : (g.comp T.subtype).range ≤ (raw a η J d).range := by
    rintro _ ⟨X,rfl⟩
    exact X.property
  have hi := Submodule.finrank_mono hb
  have limit : finrank K (g.comp T.subtype).range ≤ 1 := hi.trans small
  rw [show finrank K (Matrix (Fin 4) (Fin 4) K) = 16 by simp [Module.finrank_matrix],
    show finrank K (Matrix (Fin 3) (Fin 4) K) = 12 by simp [Module.finrank_matrix]] at h
  change finrank K T ≤ 5
  omega

theorem projected_identity (hη : η ≠ 0) (A : Test K) (C : M4 K)
    (z : V K) (hz : z ⬝ᵥ η = 1)
    (zero : ∀ x, z ᵥ* readV a (word a η J x *
      (extraTest a η J d A + a.toCoefficients.gamma C)) = 0) :
    C ∈ projectedFiber a η J d := by
  refine ⟨-(z ᵥ* A),?_⟩
  rw [map_neg]
  change -(J * first a η J d (z ᵥ* A)) = J*C
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
  apply LinearMap.ext
  intro x
  have h := zero x
  rw [mul_add,map_add,extra_read,test_read,vecMul_add,vecMul_vecMulVec,hz,one_smul] at h
  change z ᵥ* (A * (J * first a η J d x)) + x ᵥ* (J*C) = 0 at h
  rw [← vecMul_vecMul,← vecMul_vecMul,reciprocity a η J hη,vecMul_vecMul] at h
  rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_neg]
  exact (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)).symm

theorem intersection_bound (hη : η ≠ 0) :
    (extraTest a η J d).range ⊓ a.toCoefficients.gamma.range ≤
      (projectedFiber a η J d).map a.toCoefficients.gamma := by
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one η hη
  rintro _ ⟨⟨A,he⟩,C,rfl⟩
  refine ⟨C,projected_identity a η J d hη (-A) C z hz ?_,rfl⟩
  intro x
  rw [map_neg,he,neg_add_cancel,mul_zero,map_zero,vecMul_zero]

end
end Rank38
