module

public import Five344

@[expose] public section

/-! Off the active first labels, all rows of the supported tests
lie in a single kernel line. Two such tests would force the full first plane. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}

variable (a : Rect K I) (η : V K) (u : Three K) (G : Set I)
    (miss : ∀ i ∈ G, rectWord a η u i = 0)
include miss

theorem off_rows :
    a.toCoefficients.supportedTestImage G ≤ (response a η u).ker := by
  apply iSup_le
  intro C
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  have zero : C.val * realize a η z u = 0 := by
    rw [a.rotate.exact_formula]
    apply Finset.sum_eq_zero
    intro i _
    change (a.toCoefficients.beta (realize a η z u) i * a.toCoefficients.gamma C.val i) • a.U i = 0
    by_cases hi : i ∈ G
    · rw [beta_realize,Pi.mul_apply,miss i hi,zero_mul,zero_mul,zero_smul]
    rw [(Coefficients.mem_supportedTests _ _ _).mp C.property i hi,mul_zero,zero_smul]
  change (x ᵥ* C.val) ᵥ* realize a η z u = 0
  rw [vecMul_vecMul,zero,vecMul_zero]

theorem off_core (hη : η ≠ 0) :
    matrixColumnCore (Submodule.span K (a.U '' G)) ≤ coordinateHyperplane u := by
  apply (matrixColumnCore_le_evaluation _ η hη).trans
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  change u ⬝ᵥ points a η i = 0
  rw [← rectWord_value,miss i hi]

omit miss in
theorem image_capacity (d : finrank K (a.toCoefficients.supportedTestImage G) ≤ 1) :
    finrank K (a.toCoefficients.supportedTests G) ≤
      finrank K (matrixColumnCore (Submodule.span K (a.U '' G))) ∧
    (1 ≤ finrank K (a.toCoefficients.supportedTests G) →
      finrank K (a.toCoefficients.supportedTestImage G) = 1) := by
  let R := a.toCoefficients.supportedTestImage G
  let X := a.toCoefficients.supportedTests G
  by_cases z : R = ⊥
  · have t := a.supportedTests_capacity ⊤ G (fun i _ => (mem_matricesInto _ _).mpr le_top)
    unfold R at z
    rw [z,finrank_bot,mul_zero] at t
    omega
  obtain ⟨b,hb,bn⟩ := R.ne_bot_iff.mp z
  have one : finrank K R = 1 := le_antisymm d (Submodule.one_le_finrank_iff.mpr z)
  have eq : R = Submodule.span K {b} := by
    symm
    exact Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hb) (one.trans (finrank_span_singleton bn).symm).le
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one b bn
  let f := ((Matrix.mulVecBilin K K).flip y).domRestrict X
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C h
    have ev : C.val *ᵥ y = 0 := h
    apply Subtype.ext
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,Submodule.coe_zero,map_zero]
    apply LinearMap.ext
    intro x
    have mem : x ᵥ* C.val ∈ R :=
      le_iSup (fun D : X => D.val.vecMulLinear.range) C ⟨_,rfl⟩
    rw [eq] at mem
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem
    have h0 := congrArg (fun z => y ⬝ᵥ z) ht
    change y ⬝ᵥ (t • b) = y ⬝ᵥ (x ᵥ* C.val) at h0
    rw [dotProduct_smul,hy,smul_eq_mul,mul_one,dotProduct_comm y,← dotProduct_mulVec,
      ev,dotProduct_zero] at h0
    change x ᵥ* C.val = 0
    rw [← ht,h0,zero_smul]
  have sub : f.range ≤ matrixColumnCore (Submodule.span K (a.U '' G)) := by
    rintro _ ⟨C,rfl⟩ q
    have h := a.mul_mem_span_of_gamma_supported G C.val
      ((Coefficients.mem_supportedTests _ _ _).mp C.property) (vecMulVec y q)
    rw [mul_vecMulVec] at h
    exact h
  have lo := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at lo
  exact ⟨lo,fun _ => one⟩

theorem off_plane [Infinite K] (hr : Fintype.card I = 32) (n : Normal a η)
    (un : u ≠ 0)
    (d : finrank K (a.toCoefficients.supportedTestImage G) ≤ 1)
    (x : 2 ≤ finrank K (a.toCoefficients.supportedTests G)) :
    finrank K (a.toCoefficients.supportedTestImage G) = 1 ∧ G.ncard ≤ 10 ∧
    8 ≤ finrank K (Submodule.span K (a.U '' G)) := by
  let H := coordinateHyperplane u
  have dh : finrank K H = 2 := by
    have e := hyper_dim u un
    unfold H
    omega
  obtain ⟨lo,one⟩ := image_capacity a G d
  have eq := Submodule.eq_of_le_of_finrank_le
    (off_core a η u G miss n.nonzero) (dh.le.trans (x.trans lo))
  have cols (i : I) (hi : i ∈ G) : (a.U i).transpose ∈ matricesInto (S := Fin 4) H := by
    have mem : a.U i *ᵥ η ∈ matrixColumnCore (Submodule.span K (a.U '' G)) := by
      rw [eq]
      change u ⬝ᵥ points a η i = 0
      rw [← rectWord_value,miss i hi]
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    exact eq.le (n.gen G i hi mem v)
  have h := Submodule.finrank_mono (matricesColumns_le_of_le_core _ H eq.ge)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin,dh] at h
  exact ⟨one (by omega),(plane_cap a H dh hr η n G cols).2,h⟩

end
end Rect33

#print axioms Rect33.off_rows
#print axioms Rect33.off_plane

