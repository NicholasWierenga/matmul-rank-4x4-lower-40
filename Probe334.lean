module

public import Window334
public import RectPencil

@[expose] public section

/-! At e=6 the annihilator cannot contain any two-dimensional space
consisting entirely of rank-one tests. Such a space would produce a
nonsingular 2 by 2 to 2 bilinear operation. Consequently *every*
nonzero column map compatible with the physical conductor is injective. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)
abbrev physSpan := a.toCoefficients.physicalContractionSpan η Set.univ
abbrev Map3 (K : Type*) [Field K] := Test K →ₗ[K] P K

theorem test_nz (w : Window a η) (x : S K) (v : P K) (xn : x ≠ 0) (vn : v ≠ 0)
    (z : coordinateHyperplane η)
    (h : ∀ q ∈ physSpan a η, z.val ⬝ᵥ q (vecMulVec x v) = 0) : z = 0 := by
  let A := vecMulVec η v
  let B := vecMulVec x z.val
  have hm : a.toCoefficients.alpha A ∈ M a η :=
    ⟨_,(hyperplaneInput η v).property,rfl⟩
  have hb : a.toCoefficients.beta B ∈ restB a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [Matrix.vecMulLinear_apply,show B = vecMulVec x z.val from rfl,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ z.property
  have he : a.toCoefficients.alpha A * a.toCoefficients.beta B = 0 := by
    funext i
    change a.toCoefficients.alpha (vecMulVec η v) i *
      a.toCoefficients.beta (vecMulVec x z.val) i = 0
    rw [← Coefficients.physicalContraction_rankOne]
    exact h _ (Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩)
  rcases w.nz _ hm _ hb he with ha | hb'
  · have h0 : A = 0 := a.alpha_injective (ha.trans (map_zero _).symm)
    exact (vn (((outerProduct_eq_zero_iff _ _).mp h0).resolve_left w.nonzero)).elim
  · have h0 : B = 0 := a.beta_injective (hb'.trans (map_zero _).symm)
    exact Subtype.ext (((outerProduct_eq_zero_iff _ _).mp h0).resolve_left xn)

section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (J : X →ₗ[K] Test K)

def trivialPart : Submodule K (Map3 K) :=
  physSpan a η ⊓ ⨅ x : X, (Submodule.span K {η}).comap (LinearMap.applyₗ (J x))

omit [FiniteDimensional K X] in
theorem trivial_dim (w : Window a η) (he : finrank K (E a η) = 6)
    (hz : ∀ x, ∀ C ∈ Phys a η, matrixTracePairing C (J x) = 0) :
    24 ≤ finrank K (trivialPart a η J) := by
  let U := trivialPart a η J
  let b := matrixTracePairing (K := K) (P := Fin 3) (S := Fin 4)
  have h1 (C) : separableMap b η C ∈ U := by
    refine ⟨a.trace_separable_mem_physicalContractionSpan η C,(Submodule.mem_iInf _).mpr ?_⟩
    intro x
    exact Submodule.smul_mem _ (b C (J x)) (Submodule.subset_span (Set.mem_singleton η))
  have h2 (C) (hc : C ∈ Phys a η) (θ : P K) : separableMap b θ C ∈ U := by
    refine ⟨a.conductorPhysicalSpace_separable_mem η w.nonzero Set.univ (by intros; trivial)
      C hc θ,(Submodule.mem_iInf _).mpr ?_⟩
    intro x
    change matrixTracePairing C (J x) • θ ∈ Submodule.span K {η}
    rw [hz x C hc,zero_smul]
    exact Submodule.zero_mem _
  have h := finrank_le_of_separable_maps_and_line b matrixTracePairing_injective
    (Phys a η) U η w.nonzero h1 h2
  rw [Module.finrank_matrix,Fintype.card_fin,Fintype.card_fin,dim_phys,he,finrank_self] at h
  exact h

local instance : AddCommGroup (physSpan a η) :=
  Submodule.addCommGroup (R := K) (M := Map3 K) (physSpan a η)

def smallPart : Submodule K (physSpan a η) :=
  (trivialPart a η J).comap (physSpan a η).subtype

local instance : AddCommGroup (smallPart a η J).dualAnnihilator :=
  Submodule.addCommGroup (R := K) (M := Dual K (physSpan a η)) _

omit [FiniteDimensional K X] in
theorem dual_dim (w : Window a η) (he : finrank K (E a η) = 6)
    (hz : ∀ x, ∀ C ∈ Phys a η, matrixTracePairing C (J x) = 0) :
    finrank K (smallPart a η J).dualAnnihilator ≤ 2 := by
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (smallPart a η J)
  have eq : finrank K (smallPart a η J) = finrank K (trivialPart a η J) := by
    rw [← Submodule.finrank_map_subtype_eq]
    unfold smallPart
    rw [Submodule.map_comap_eq,Submodule.range_subtype,
      inf_eq_right.mpr (show trivialPart a η J ≤ physSpan a η from inf_le_left)]
  have low : 24 ≤ finrank K (smallPart a η J) := (trivial_dim a η J w he hz).trans_eq eq.symm
  have hi := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,w.length] at hi
  change finrank K (physSpan a η) ≤ 26 at hi
  omega

def probe : coordinateHyperplane η →ₗ[K] X →ₗ[K] (smallPart a η J).dualAnnihilator := by
  let p (z : coordinateHyperplane η) (x : X) : Dual K (physSpan a η) :=
    (dotProductBilin K K z.val).comp ((LinearMap.applyₗ (J x)).comp (physSpan a η).subtype)
  have hp (z : coordinateHyperplane η) (x : X) : p z x ∈ (smallPart a η J).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro q hq
    have h : q.val ∈ trivialPart a η J := hq
    have hl : q.val (J x) ∈ Submodule.span K {η} := (Submodule.mem_iInf _).mp h.2 x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hl
    change z.val ⬝ᵥ q.val (J x) = 0
    rw [← hc,dotProduct_smul,dotProduct_comm,show η ⬝ᵥ z.val = 0 from z.property,smul_zero]
  refine {
    toFun := fun z =>
      { toFun := fun x => ⟨p z x,hp z x⟩
        map_add' := ?_
        map_smul' := ?_ }
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    change z.val ⬝ᵥ q.val (J (x+y)) = z.val ⬝ᵥ q.val (J x) + z.val ⬝ᵥ q.val (J y)
    rw [map_add,map_add,dotProduct_add]
  · intro c x
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    change z.val ⬝ᵥ q.val (J (c • x)) = c • (z.val ⬝ᵥ q.val (J x))
    rw [map_smul,map_smul,dotProduct_smul]
  · intro z w
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    exact add_dotProduct z.val w.val (q.val (J x))
  · intro c z
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    exact smul_dotProduct c z.val (q.val (J x))

theorem no_simple_plane [IsAlgClosed K] (w : Window a η) (he : finrank K (E a η) = 6)
    (hz : ∀ x, ∀ C ∈ Phys a η, matrixTracePairing C (J x) = 0)
    (hr : ∀ x, x ≠ 0 → ∃ y : S K, ∃ u : P K, y ≠ 0 ∧ u ≠ 0 ∧ J x = vecMulVec y u) :
    finrank K X ≤ 1 := by
  have nz : ∀ z x, probe a η J z x = 0 → z = 0 ∨ x = 0 := by
    intro z x h
    by_cases hx : x = 0
    · exact Or.inr hx
    obtain ⟨y,u,hy,hu,e⟩ := hr x hx
    left
    apply test_nz a η w y u hy hu z
    intro q hq
    rw [← e]
    exact DFunLike.congr_fun (congrArg Subtype.val h) ⟨q,hq⟩
  by_cases zero : finrank K X = 0
  · omega
  let _ : Nontrivial X := finrank_pos_iff.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let F := (probe a η J).flip x
  have k : F.ker = ⊥ := (LinearMap.ker_eq_bot' (f := F)).mpr
    fun z h => (nz z x h).resolve_right hx
  have rank := F.finrank_range_add_finrank_ker
  rw [k,finrank_bot,add_zero] at rank
  have low := rank.symm.le.trans F.range.finrank_le
  have df := dimF η w.nonzero
  have high := dual_dim a η J w he hz
  let _ : Nontrivial (coordinateHyperplane η) := finrank_pos_iff.mp (by omega :
    0 < finrank K (coordinateHyperplane η))
  apply finrank_right_le_one_of_nonsingular_bilinear (K := K) (T := ↥(coordinateHyperplane η))
    (V := ↥(smallPart a η J).dualAnnihilator) _ (probe a η J) nz
  exact le_antisymm low (high.trans_eq df.symm)

end

end
end Rank334

#print axioms Rank334.no_simple_plane

