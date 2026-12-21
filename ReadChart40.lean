module

public import TightBound40

@[expose] public section

/-! Contract projected physical generators by any row in the
normalizing hyperplane. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K]

def readChart (z : V K) : Rank38.PhysMap K →ₗ[K] Chart K where
  toFun Q := Matrix.of fun i j => (z ᵥ* Rank38.onRow (Pi.single i 1) Q) j
  map_add' := by
    intro P Q
    ext i j
    simp only [Matrix.of_apply,map_add,vecMul_add,Pi.add_apply,Matrix.add_apply]
  map_smul' := by
    intro c Q
    ext i j
    simp only [Matrix.of_apply,map_smul,vecMul_smul,Pi.smul_apply,Matrix.smul_apply,RingHom.id_apply]

theorem read_separable (z θ : V K) (C : Chart K) :
    readChart z (separableMap matrixTracePairing θ C) = (z ⬝ᵥ θ) • C := by
  ext i j
  simp [readChart,Rank38.sep_row,vecMul_vecMulVec,single_vecMul]

variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K}

theorem read_generator (a : Square K I) (η : V K) (J : Chart K) (z : V K) (k : I) :
    readChart z (contraction a η J k) = vecMulVec (evaluatedAt a η J k) (z ᵥ* a.V k) := by
  ext i j
  simp only [readChart,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Rank38.contraction_row,
    value,← dotProduct_mulVec,single_dotProduct,one_mul,vecMul_smul,Pi.smul_apply,
    vecMulVec_apply,smul_eq_mul]

def carried (η : V K) (H : Submodule K (Chart K)) : Submodule K (Rank38.PhysMap K) :=
  ⨅ z : coordinateHyperplane η, H.comap (readChart z.val)

theorem carried_read (H : Submodule K (Chart K)) {Q : Rank38.PhysMap K}
    (h : Q ∈ carried η H) (z : V K) (hz : z ∈ coordinateHyperplane η) :
    readChart z Q ∈ H :=
  (Submodule.mem_iInf _).mp h ⟨z,hz⟩

theorem carried_lower (fr : Frame a η J R)
    (H : Submodule K (Chart K)) (into : ∀ C ∈ H, ∀ θ : V K,
      separableMap matrixTracePairing θ C ∈ restricted a η J) :
    12 + 3 * finrank K H ≤
      finrank K ↥(restricted a η J ⊓ carried η H : Submodule K (Rank38.PhysMap K)) := by
  let S := restricted a η J ⊓ carried η H
  have line (C : Chart K) : separableMap matrixTracePairing η C ∈ S := by
    refine ⟨all_separated a η J R fr.hR C,(Submodule.mem_iInf _).mpr ?_⟩
    intro z
    rw [Submodule.mem_comap,read_separable,dotProduct_comm,
      show η ⬝ᵥ z.val = 0 from z.property,zero_smul]
    exact H.zero_mem
  have all (C : Chart K) (hc : C ∈ H) (θ : V K) : separableMap matrixTracePairing θ C ∈ S := by
    refine ⟨into C hc θ,(Submodule.mem_iInf _).mpr ?_⟩
    intro z
    rw [Submodule.mem_comap,read_separable]
    exact H.smul_mem _ hc
  have lo := finrank_le_of_separable_maps_and_line
    (matrixTracePairing (K:=K) (P:=Fin 3) (S:=Fin 4)) matrixTracePairing_injective H S η fr.hη line all
  rw [Fintype.card_fin,show finrank K (Chart K) = 12 by simp [Chart,Module.finrank_matrix]] at lo
  exact lo

theorem read_move (z r : V K) (Q : Full.PhysMap K) (l : P3 K) :
    readChart z (restrictMap (vecMulVec l r) Q) = vecMulVec l (z ᵥ* Full.onRow r Q) := by
  have e (i : Fin 3) :
      Rank38.onRow (Pi.single i 1) (restrictMap (vecMulVec l r) Q) = l i • Full.onRow r Q := by
    apply Rank38.matrix_ext
    intro x
    rw [Rank38.onRow_apply,smul_mulVec,Full.onRow_apply]
    change Q (vecMulVec x (Pi.single i 1) * vecMulVec l r) = _
    rw [vecMulVec_mul,vecMul_vecMulVec,single_dotProduct,one_mul,vecMulVec_smul,map_smul]
  ext i j
  change (z ᵥ* Rank38.onRow (Pi.single i 1) (restrictMap (vecMulVec l r) Q)) j = _
  rw [e,vecMul_smul]
  rfl

end
end Length39.Small

#print axioms Length39.Small.read_move
#print axioms Length39.Small.carried_lower

