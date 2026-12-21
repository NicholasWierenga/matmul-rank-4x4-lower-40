module

public import RegularColumn40
public import NoDual26

@[expose] public section

/-! At the singular direction, the supported test image is strictly smaller than a hyperplane. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


variable {p : V K} {G : Set I} {C : M4 K}

theorem image_kill (hn : η ≠ 0) (hit : ∀ i ∈ G, a.V i *ᵥ p ∈ Submodule.span K {η})
    (hc : C ∈ a.toCoefficients.supportedTests G) : C *ᵥ p = 0 := by
  let L := Submodule.span K {η}
  let U := L.comap ((mulVecBilin K K).flip p)
  have into (B : M4 K) : B*C ∈ U := by
    rw [← Second.beta_gamma a,Second.betaOut,Fintype.linearCombination_apply]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ G
    · exact Submodule.smul_mem _ _ (hit i hi)
    rw [Pi.mul_apply,(Coefficients.mem_supportedTests _ _ _).mp hc i hi,mul_zero,zero_smul]
    exact Submodule.zero_mem _
  by_contra bad
  obtain ⟨h,unit⟩ := exists_dotProduct_eq_one _ bad
  have eq : L = ⊤ := by
    apply top_unique
    intro x _
    have mem : (vecMulVec x h * C) *ᵥ p ∈ L := into _
    rwa [← mulVec_mulVec,vecMulVec_mulVec,unit,op_smul_eq_smul,one_smul] at mem
  have d : finrank K L = 1 := finrank_span_singleton hn
  rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
  contradiction

theorem image_small_support (D : Data a η S 3) (gen : Polar.Generic a η)
    (pn : p ≠ 0) (hit : ∀ i ∈ G, a.V i *ᵥ p ∈ Submodule.span K {η})
    (hc : C ∈ a.toCoefficients.supportedTests G) :
    C ∈ a.toCoefficients.supportedTests {i | a.V i *ᵥ p = 0} := by
  classical
  have hn := D.win.prep.hη
  have cp := image_kill hn hit hc
  let z := fun i => if a.V i *ᵥ p = 0 then (0 : K) else a.toCoefficients.gamma C i
  have lift (i) (hi : i ∈ G) (nz : a.V i *ᵥ p ≠ 0) :
      i ∈ Polar.units a ∧ ∃ c : K, c • ((a.V i)⁻¹ *ᵥ η) = p := by
    obtain ⟨c,ec⟩ := Submodule.mem_span_singleton.mp (hit i hi)
    have cn : c ≠ 0 := fun e => nz (ec.symm.trans (by rw [e,zero_smul]))
    have line : η ∈ (a.V i).mulVecLin.range := by
      apply (Submodule.smul_mem_iff _ cn).mp
      rw [ec]
      exact ⟨p,rfl⟩
    have hi : i ∈ Polar.units a := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (D.win.prep.hreg _ line))
    exact ⟨hi,c,by rw [← mulVec_smul,ec,mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,one_mulVec]⟩
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  have nz : a.V i *ᵥ p ≠ 0 := hi
  by_cases ig : i ∈ G
  · obtain ⟨ui,k,ik⟩ := lift i ig nz
    obtain ⟨h,hh⟩ := exists_dotProduct_eq_one _ nz
    let w := vecMulVec p h
    have bw : a.toCoefficients.beta w i = 1 := by
      change trace (a.V i * vecMulVec p h) = 1
      rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,hh]
    have zero : z = 0 := by
      apply DoubleColumn.no_relation (a:=a.rotate) D.size
      intro B
      let X := (a.toCoefficients.beta B i) • w
      have eq : a.toCoefficients.beta B * z =
          a.toCoefficients.gamma C * a.toCoefficients.beta X := by
        funext j
        rw [Pi.mul_apply,Pi.mul_apply,show X = (a.toCoefficients.beta B i) • w from rfl,map_smul,Pi.smul_apply,smul_eq_mul]
        by_cases jg : j ∈ G
        · by_cases jz : a.V j *ᵥ p = 0
          · have kill : a.toCoefficients.beta w j = 0 := by
              change trace (a.V j * vecMulVec p h) = 0
              rw [mul_vecMulVec,jz,zero_vecMulVec,trace_zero]
            simp [z,jz,kill]
          obtain ⟨uj,l,jl⟩ := lift j jg jz
          obtain ⟨t,he⟩ := Polar.inverse_eq gen i j ui uj pn k l ik jl
          have proj (Y : M4 K) : a.toCoefficients.beta Y j = t * a.toCoefficients.beta Y i := by
            change trace (a.V j * Y) = t * trace (a.V i * Y)
            rw [he,Matrix.smul_mul,trace_smul,smul_eq_mul]
          rw [show z j = a.toCoefficients.gamma C j by simp [z,jz],proj,proj w,bw]
          ring
        simp [z,(Coefficients.mem_supportedTests _ _ _).mp hc j jg]
      change firstOut a (a.toCoefficients.beta B * z) = 0
      rw [eq,first_beta,show X = (a.toCoefficients.beta B i) • w from rfl,
        Matrix.mul_smul,show w = vecMulVec p h from rfl,mul_vecMulVec,cp,zero_vecMulVec,smul_zero]
    simpa [z,nz] using congrFun zero i
  exact (Coefficients.mem_supportedTests _ _ _).mp hc i ig

theorem image_gap [IsAlgClosed K] (D : Data a η S 3) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (pn : p ≠ 0)
    (hit : ∀ i ∈ G, a.V i *ᵥ p ∈ Submodule.span K {η})
    (high : 2 ≤ finrank K (a.toCoefficients.supportedTests G)) :
    finrank K (a.toCoefficients.supportedTestImage G) ≤ 2 := by
  let B := {i | a.V i *ᵥ p = 0}
  have sub : a.toCoefficients.supportedTests G ≤ a.toCoefficients.supportedTests B :=
    fun _ hc => image_small_support D gen pn hit hc
  have inc : a.toCoefficients.supportedTestImage G ≤ a.toCoefficients.supportedTestImage B := by
    apply iSup_le
    intro C
    exact le_iSup (fun X : a.toCoefficients.supportedTests B => X.val.vecMulLinear.range)
      ⟨C.val,sub C.property⟩
  by_contra! large
  have mass := a.supportedTestImage_mass B
  rw [Fintype.card_fin] at mass
  have low := Submodule.finrank_mono inc
  let b := a.rotate.reflect
  let L := coordinateHyperplane p
  have dim : finrank K L = 3 := Nat.add_right_cancel (hyper_dim _ pn)
  have cols (i) (hi : i ∈ B) :
      (b.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    change a.V i ∈ _
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    change p ⬝ᵥ (x ᵥ* a.V i) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,show a.V i *ᵥ p = 0 from hi,dotProduct_zero]
  have hn := D.win.prep.hn
  have bn : b.toCoefficients.NonzeroTerms := by
    intro i
    change (a.V i).transpose ≠ 0 ∧ (a.U i).transpose ≠ 0 ∧ (a.W i).transpose ≠ 0
    exact ⟨fun h => (hn i).2.1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).2.2 (transpose_injective (h.trans transpose_zero.symm))⟩
  let E := Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K
  have full : 12 ≤ finrank K (Submodule.span K (b.U '' B)) := by
    have eq : (Submodule.span K (a.V '' B)).map E.toLinearMap = Submodule.span K (b.U '' B) := by
      rw [Submodule.map_span,← Set.image_comp]
      rfl
    rw [← eq,LinearEquiv.finrank_map_eq]
    omega
  have bound := carrier_one rect bn D.size L B dim cols full
  have le : (a.toCoefficients.supportedTests G).map E.toLinearMap ≤
      b.toCoefficients.supportedTests B := by
    rintro _ ⟨C,hC,rfl⟩
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    change trace ((a.W i).transpose * C.transpose) = 0
    rw [← transpose_mul,trace_transpose,trace_mul_comm]
    exact (Coefficients.mem_supportedTests _ _ _).mp (sub hC) i hi
  have cost := (Submodule.finrank_mono le).trans bound
  rw [LinearEquiv.finrank_map_eq] at cost
  omega

end
end Length39.Three

#print axioms Length39.Three.image_gap

