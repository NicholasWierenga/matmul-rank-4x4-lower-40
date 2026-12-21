module

public import Generic
public import YangBridge
public import MMRank.ReciprocalColumnSpace

@[expose] public section

/-!
Stationarity after restriction to a three-plane. We transfer the reciprocal
column calculation of MMRank.StationaryConductorPlane through an injective
restriction of the projection on the evaluated support.
-/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev groupCore (G : Set I) := matrixColumnCore (Submodule.span K (a.U '' G))

theorem core_le (hη : η ≠ 0) (G : Set I) :
    groupCore a G ≤ evaluated a η G := by
  apply (matrixColumnCore_le_evaluation _ η hη).trans
  rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
  rintro _ ⟨i,hi,rfl⟩
  exact Submodule.subset_span ⟨i,hi,rfl⟩

theorem small_span (hJ : Function.Injective J.vecMulLinear) (hg : Generic a η J)
    (G : Set I) (u : P3 K) (hu : u ≠ 0)
    (hz : ∀ i ∈ G, word a η J u i = 0) :
    evaluated a η G ≠ ⊤ ∧ finrank K (evaluated a η G) ≤ 2 := by
  have h0 : u ᵥ* J ≠ 0 := fun h => hu (hJ (h.trans (map_zero _).symm))
  have le : evaluated a η G ≤ coordinateHyperplane (u ᵥ* J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (value a η J u i).symm.trans (hz i hi)
  have hp : evaluated a η G ≠ ⊤ := by
    intro he
    have ht := le
    rw [he,top_le_iff] at ht
    have hd := hyper_dim _ h0
    rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    contradiction
  refine ⟨hp,?_⟩
  have hm : (evaluated a η G).map J.mulVecLin ≤ coordinateHyperplane u := by
    rintro _ ⟨x,hx,rfl⟩
    change u ⬝ᵥ (J *ᵥ x) = 0
    rw [dotProduct_mulVec]
    exact le hx
  have hi := Submodule.finrank_mono hm
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (hg G hp)] at hi
  have hd := hyper_dim u hu
  omega

theorem columns (d : D3 a η J) (u : P3 K) (x : V K) :
    first a η J d u *ᵥ x ∈ groupCore a {i | d.val i ≠ 0} := by
  intro y
  rw [← Matrix.mul_vecMulVec]
  apply a.mul_mem_span_of_gamma_supported
  intro i hi
  have hz : d.val i = 0 := by simpa using hi
  rw [gamma_first, Pi.mul_apply, hz, mul_zero]

theorem stationary (hη : η ≠ 0) (hg : Generic a η J)
    (d : D3 a η J) (hp : evaluated a η {i | d.val i ≠ 0} ≠ ⊤) :
    evaluated a η {i | d.val i ≠ 0} ≤ groupCore a {i | d.val i ≠ 0} := by
  classical
  let G := {i | d.val i ≠ 0}
  let H := groupCore a G
  let L := evaluated a η G
  let C := (mulLeftLinearMap (Fin 4) K J).comp (first a η J d)
  have sym (x y : P3 K) : x ᵥ* C y = y ᵥ* C x := by
    change x ᵥ* (J * first a η J d y) = y ᵥ* (J * first a η J d x)
    rw [← vecMul_vecMul,← vecMul_vecMul,reciprocity a η J hη]
  have sub : matrixColumnSpan C.range ≤ H.map J.mulVecLin := by
    apply iSup_le
    rintro ⟨_,u,rfl⟩ _ ⟨x,rfl⟩
    refine ⟨first a η J d u *ᵥ x,columns a η J d u x,?_⟩
    change J *ᵥ (first a η J d u *ᵥ x) = x ᵥ* (J * first a η J d u).transpose
    rw [vecMul_transpose,mulVec_mulVec]
  have hzero (u : P3 K) (hu : C u = 0) : first a η J d u = 0 := by
    have hz : J * first a η J d u = 0 := hu
    have hx (x : V K) : first a η J d u *ᵥ x = 0 := by
      let v : L := ⟨_,core_le a η hη G (columns a η J d u x)⟩
      have he : J.mulVecLin.domRestrict L v = J.mulVecLin.domRestrict L 0 := by
        rw [map_zero]
        change J *ᵥ (first a η J d u *ᵥ x) = 0
        rw [mulVec_mulVec,hz,zero_mulVec]
      exact congrArg Subtype.val (hg G hp he)
    ext i j
    simpa using congrFun (hx (Pi.single j 1)) i
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have hm : J *ᵥ (a.U i *ᵥ η) ∈ matrixColumnSpan C.range := by
    rw [reciprocal_columnSpan_eq_orthogonal_ker C sym]
    intro u hu
    have he := congrFun (gamma_first a η J d u) i
    rw [hzero u hu,map_zero,Pi.zero_apply,Pi.mul_apply,value] at he
    change u ⬝ᵥ (J *ᵥ (a.U i *ᵥ η)) = 0
    rw [dotProduct_mulVec]
    exact (mul_eq_zero.mp he.symm).resolve_right hi
  obtain ⟨y,hy,hye⟩ := sub hm
  have hy' : y ∈ L := core_le a η hη G hy
  have hx' : a.U i *ᵥ η ∈ L := Submodule.subset_span ⟨i,hi,rfl⟩
  have he : (⟨y,hy'⟩ : L) = ⟨a.U i *ᵥ η,hx'⟩ := hg G hp hye
  change a.U i *ᵥ η ∈ H
  rw [← show y = a.U i *ᵥ η from congrArg Subtype.val he]
  exact hy

theorem nozero (hη : η ≠ 0) (hηg : MatrixColumnGeneric a.U η)
    (hJ : Function.Injective J.vecMulLinear) (hg : Generic a η J)
    (h1 : (1 : I → K) ∈ M3 a η J) (hlen : Fintype.card I ≤ 36) :
    ∀ m ∈ M3 a η J, ∀ w ∈ D3 a η J, m * w = 0 → m = 0 ∨ w = 0 := by
  rintro _ ⟨u,rfl⟩ w hw he
  by_cases hu : u = 0
  · exact Or.inl (by rw [hu,map_zero])
  right
  by_contra hn
  let G := {i | w i ≠ 0}
  have hz (i) (hi : i ∈ G) : word a η J u i = 0 :=
    (mul_eq_zero.mp (congrFun he i)).resolve_right hi
  obtain ⟨hp,hsmall⟩ := small_span a η J hJ hg G u hu hz
  have hstat : evaluated a η G ≤ groupCore a G := stationary a η J hη hg ⟨w,hw⟩ hp
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) (evaluated a η G) := by
    intro i hi
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [Matrix.vecMulLinear_apply,vecMul_transpose]
    exact core_le a η hη G (hηg G i hi (hstat (Submodule.subset_span ⟨i,hi,rfl⟩)) x)
  have hfull := M_sub a η J h1
  have hpos : 1 ≤ finrank K (evaluated a η G) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨x,hx⟩ := a.exists_normalizing_row η hη hfull
    apply Submodule.one_le_finrank_iff.mpr
    intro eq
    have hm : a.U i *ᵥ η ∈ evaluated a η G := Submodule.subset_span ⟨i,hi,rfl⟩
    rw [eq,Submodule.mem_bot] at hm
    have e := hx i
    rw [hm,dotProduct_zero] at e
    exact zero_ne_one e
  have empty : a.toCoefficients.supportedTests G = ⊥ := by
    by_cases hdim : finrank K (evaluated a η G) = 1
    · exact (line_support a η hη hfull _ G cols hdim hlen).1
    · have ht : finrank K (evaluated a η G) = 2 :=
        Nat.le_antisymm hsmall (Nat.succ_le_of_lt (lt_of_le_of_ne hpos (Ne.symm hdim)))
      exact (plane_exclusion a η hη hfull _ G cols ht hlen).1
  obtain ⟨C,hc⟩ := conductor_le_of_one_mem a.toCoefficients.gamma.range _ h1 hw
  have hm : C ∈ a.toCoefficients.supportedTests G := by
    rw [Coefficients.mem_supportedTests]
    intro i hi
    rw [hc]
    exact not_ne_iff.mp hi
  rw [empty, Submodule.mem_bot] at hm
  apply hn
  rw [← hc,hm,map_zero]

theorem growth (hη : η ≠ 0) (hηg : MatrixColumnGeneric a.U η)
    (hJ : Function.Injective J.vecMulLinear) (hg : Generic a η J)
    (h1 : (1 : I → K) ∈ M3 a η J) (hlen : Fintype.card I ≤ 36)
    (hd : 0 < finrank K (D3 a η J)) :
    finrank K (D3 a η J) + 2 ≤ finrank K (E3 a η J) := by
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J hη hJ)]
    simp [P3]
  have h := coordinate_product_growth_of_noZeroDivisors (M3 a η J) (D3 a η J)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp hd)
    (nozero a η J hη hηg hJ hg h1 hlen)
  rw [hm] at h
  unfold E3
  omega

end
end Projection44
