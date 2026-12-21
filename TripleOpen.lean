module

public import RetainThree

@[expose] public section

/-! Simultaneous lifting of relations involving up to three
coordinates of the second code. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

def Triples (a : Square K I) (η : V K) : Prop :=
  ∀ (i j k : I) (B : M4 K), ∃ x ∈ B0 a η, x i = a.toCoefficients.beta B i ∧
    x j = a.toCoefficients.beta B j ∧ x k = a.toCoefficients.beta B k

theorem triples_open [Infinite K] (a : Square K I) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧ ∀ η ∈ S, Triples a η := by
  let C := fun i => (LinearMap.proj i).comp a.toCoefficients.beta
  let T : I × I × I → M4 K →ₗ[K] K × K × K :=
    fun p => (C p.1).prod ((C p.2.1).prod (C p.2.2))
  choose S op ne good using fun p => retain (T p) (by simp [finrank_prod])
  obtain ⟨U,hU,nU,all⟩ := finite_inter S op ne
  refine ⟨U,hU,nU,?_⟩
  intro η hη i j k B
  obtain ⟨A,zero,e⟩ := good (i,j,k) η (all η hη _) B
  have sub : A ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* A) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,zero,dotProduct_zero]
  exact ⟨_,⟨A,sub,rfl⟩,congrArg Prod.fst e,congrArg (fun p => p.2.1) e,
    congrArg (fun p => p.2.2) e⟩

end
end High39.Last
