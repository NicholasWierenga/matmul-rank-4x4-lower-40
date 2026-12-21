module

public import DetectorSize

@[expose] public section

/-! A second conductor element gives a quadratic measurement of
the physical contractions. A common annihilator forces six extra
dimensions beyond the elementary separable maps. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (z : Z3 a η J)

def quadratic (x : P3 K) : P3 K →ₗ[K] Dual K (PhysMap K) where
  toFun y := (matrixTracePairing (second a η J z y)).comp (onRow x)
  map_add' := by intros;rw [map_add,map_add,LinearMap.add_comp]
  map_smul' := by intros;rw [map_smul,map_smul,LinearMap.smul_comp,RingHom.id_apply]

theorem quadratic_value (x y : P3 K) (Q : PhysMap K) :
    quadratic a η J z x y Q = trace (onRow x Q * second a η J z y) :=
  matrixTracePairing_apply _ _

theorem quadratic_contraction (x y : P3 K) (i : I) :
    quadratic a η J z x y (contraction a η J i) =
      z.val i * ((x ⬝ᵥ evaluatedAt a η J i)*(y ⬝ᵥ evaluatedAt a η J i)) := by
  have h := congrFun (beta_second a η J z y) i
  change trace (a.V i * second a η J z y) = word a η J y i * z.val i at h
  rw [quadratic_value,contraction_row,Matrix.smul_mul,trace_smul,smul_eq_mul,h,
    value,value,evaluatedAt,dotProduct_mulVec x J,dotProduct_mulVec y J]
  ring

def unseen := restricted a η J ⊓ ⨅ u, ⨅ v, (quadratic a η J z u v).ker

theorem unseen_extra (R : Test K) (fr : Frame a η J R) (safe : safeAmple (pts a η) J)
    (nz : z ≠ 0) :
    finrank K (unseen a η J z) + 6 ≤ finrank K (restricted a η J) := by
  let D := Submodule.span K {z.val}
  have pos : D ≠ ⊥ := fun h => nz (Subtype.ext (show z.val ∈ (⊥ : Submodule K (I → K)) by
    rw [← h];exact Submodule.subset_span (Set.mem_singleton _)))
  have sub : M3 a η J * D ≤ B0 a η := by
    rw [mul_le_iff_le_conductor]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr z.property
  obtain ⟨A,ha,_,off⟩ := safe _ (ample_active _ _ _ R fr D pos sub)
  have live (i : I) (hi : i ∈ A) : z.val i ≠ 0 := by
    obtain ⟨w,hw,hn⟩ := ha hi
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact fun e => hn (by rw [Pi.smul_apply,e,smul_zero])
  let L := restricted a η J
  let S := (unseen a η J z).comap L.subtype
  let T : I → L := fun i => ⟨_,member a η J i⟩
  let F : P3 K → P3 K →ₗ[K] Dual K L := fun u =>
    { toFun := fun v => (quadratic a η J z u v).comp L.subtype
      map_add' := by intros;rw [map_add,LinearMap.add_comp]
      map_smul' := by intros;rw [map_smul,LinearMap.smul_comp,RingHom.id_apply] }
  have hs (u v : P3 K) : F u v ∈ S.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro Q hQ
    have h : Q.val ∈ unseen a η J z := hQ
    have hz : Q.val ∈ ⨅ x, ⨅ y, (quadratic a η J z x y).ker := h.2
    rw [Submodule.mem_iInf] at hz
    have h1 := hz u
    rw [Submodule.mem_iInf] at h1
    exact h1 v
  have eq : S.map L.subtype = unseen a η J z := by
    apply le_antisymm (Submodule.map_comap_le _ _)
    exact fun Q hQ => ⟨⟨Q,hQ.1⟩,hQ,rfl⟩
  let _ : AddCommGroup L := Submodule.addCommGroup (R:=K) (M:=PhysMap K) L
  have hb := detector_size (X:=↥L) _ _ off z.val live T F (quadratic_contraction _ _ _ z) S hs
  rw [← Submodule.finrank_map_subtype_eq L S,eq] at hb
  exact hb

end
end Square39
