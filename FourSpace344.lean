module

public import NoGlobal344
public import ScaleLow344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! The annihilator of the physical tests detects at most two independent
words after taking the quotient by the chosen column. -/
structure Frame (a : Rect K I) (η : V K) : Prop extends Window a η where
  hz : finrank K (Z a η) = 4
  he : finrank K (E a η) = 6
  hr : Fintype.card I = 32

abbrev L (a : Rect K I) (η : V K) : Submodule K (Test K) :=
  (matrixTracePairing.comp (Phys a η).subtype).flip.ker

def coeff (a : Rect K I) (η : V K) (g : V K) : Test K →ₗ[K] (I → K) :=
  LinearMap.pi fun i => (dotProductBilin K K g).comp
    (a.toCoefficients.physicalContraction η i)

def words (a : Rect K I) (η : V K) (F : Submodule K (V K)) :=
  ⨆ g : F, (L a η).map (coeff a η g.val)

abbrev delta (a : Rect K I) (η : V K) := words a η (coordinateHyperplane η)
abbrev total (a : Rect K I) (η : V K) := words a η ⊤

theorem in_words {F : Submodule K (V K)} {g : V K} (hg : g ∈ F)
    {T : Test K} (hT : T ∈ L a η) : coeff a η g T ∈ words a η F :=
  (le_iSup (fun g : F => (L a η).map (coeff a η g.val)) ⟨g,hg⟩) ⟨T,hT,rfl⟩

theorem reconstruct (g : V K) (T : Test K) :
    gammaOut a (coeff a η g T) = (g ⬝ᵥ η) • T := by
  rw [gammaOut,Fintype.linearCombination_apply]
  exact a.physicalContraction_reconstruction η T g

theorem six (h : Frame a η) : 6 ≤ finrank K (L a η) := by
  let f := (matrixTracePairing.comp (Phys a η).subtype).flip
  have d := f.finrank_range_add_finrank_ker
  have b := f.range.finrank_le
  rw [Module.finrank_linearMap,finrank_self,mul_one,dim_phys,h.he] at b
  rw [Module.finrank_matrix,finrank_self,Fintype.card_fin,Fintype.card_fin] at d
  change 6 ≤ finrank K f.ker
  omega

theorem reconstruct_size (h : Frame a η) :
    6 + finrank K (delta a η) ≤ finrank K (total a η) := by
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ h.n.nonzero
  let X := total a η
  let f := (gammaOut a).domRestrict X
  have low : L a η ≤ f.range := by
    intro T hT
    refine ⟨⟨_,in_words (Submodule.mem_top (x:=g)) hT⟩,?_⟩
    change gammaOut a (coeff a η g T) = T
    rw [reconstruct,hg,one_smul]
  have sub : delta a η ≤ f.ker.map X.subtype := by
    apply iSup_le
    intro g
    rintro _ ⟨T,hT,rfl⟩
    refine ⟨⟨_,in_words (Submodule.mem_top (x:=g.val)) hT⟩,?_,rfl⟩
    change gammaOut a (coeff a η g.val T) = 0
    rw [reconstruct,dotProduct_comm,show η ⬝ᵥ g.val = 0 from g.property,zero_smul]
  have b := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at b
  exact (Nat.add_le_add ((six h).trans (Submodule.finrank_mono low)) b).trans_eq
    f.finrank_range_add_finrank_ker

abbrev Space (a : Rect K I) (η : V K) :=
  a.toCoefficients.physicalContractionSpan η Set.univ

abbrev Neg (a : Rect K I) (η : V K) :=
  Space a η ⊓ ⨅ T : L a η, (Submodule.span K {η}).comap (LinearMap.applyₗ T.val)

local instance : AddCommGroup (Space a η) :=
  Submodule.addCommGroup (R:=K) (M:=Test K →ₗ[K] V K) _

theorem neg_low (h : Frame a η) : 30 ≤ finrank K (Neg a η) := by
  let b := matrixTracePairing (K:=K) (P:=Fin 3) (S:=Fin 4)
  have hi (C) : separableMap b η C ∈ Neg a η := by
    refine ⟨a.trace_separable_mem_physicalContractionSpan η C,(Submodule.mem_iInf _).mpr ?_⟩
    intro T
    exact Submodule.smul_mem _ (b C T.val) (Submodule.mem_span_singleton_self _)
  have all (C) (hc : C ∈ Phys a η) (v : V K) : separableMap b v C ∈ Neg a η := by
    refine ⟨a.conductorPhysicalSpace_separable_mem η h.n.nonzero Set.univ (by intros; trivial)
      C hc v,(Submodule.mem_iInf _).mpr ?_⟩
    intro T
    have hz : b C T.val = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp T.property) ⟨C,hc⟩
    change b C T.val • v ∈ Submodule.span K {η}
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have d := finrank_le_of_separable_maps_and_line b matrixTracePairing_injective
    (Phys a η) (Neg a η) η h.n.nonzero hi all
  rw [Module.finrank_matrix,finrank_self,Fintype.card_fin,Fintype.card_fin,dim_phys,h.he] at d
  exact d

theorem delta_small (h : Frame a η) : finrank K (delta a η) ≤ 2 := by
  let S := Space a η
  let X := (Neg a η).comap S.subtype
  let v (i : I) : S := ⟨a.toCoefficients.physicalContraction η i,
    Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩⟩
  let f : X.dualAnnihilator →ₗ[K] (I → K) :=
    LinearMap.pi fun i => (LinearMap.applyₗ (v i)).domRestrict X.dualAnnihilator
  have sub : delta a η ≤ f.range := by
    apply iSup_le
    intro g
    rintro _ ⟨T,hT,rfl⟩
    let l := (dotProductBilin K K g.val).comp ((LinearMap.applyₗ T).domRestrict S)
    refine ⟨⟨l,(Submodule.mem_dualAnnihilator _).mpr ?_⟩,rfl⟩
    intro q hq
    have mem : q.val ∈ Neg a η := hq
    have line : q.val T ∈ Submodule.span K {η} := (Submodule.mem_iInf _).mp mem.2 ⟨T,hT⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp line
    change g.val ⬝ᵥ q.val T = 0
    rw [← hc,dotProduct_smul,dotProduct_comm,show η ⬝ᵥ g.val = 0 from g.property,smul_zero]
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq X
  have eq : finrank K X = finrank K (Neg a η) := by
    rw [← Submodule.finrank_map_subtype_eq]
    unfold X
    rw [Submodule.map_comap_eq,Submodule.range_subtype,
      inf_eq_right.mpr (show Neg a η ≤ S from inf_le_left)]
  have low := neg_low h
  have hi := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.hr] at hi
  change finrank K S ≤ 32 at hi
  apply (Submodule.finrank_mono sub).trans
  apply f.finrank_range_le.trans
  omega

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.delta_small

