module

public import IncidentData
public import RawBlock

@[expose] public section

/-! Matrix readings of the incident lifts. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)

abbrev P := coordinateHyperplane B.r

theorem p_dim : finrank K B.P = 3 := by
  have h : finrank K B.P+1 = 4 := hyper_dim _ B.rn
  omega

theorem at_center (f : V K) (hf : f ∈ B.P) (k : B.W) :
    B.lift f k ∈ atZ a η f := by
  rw [atZ_iff]
  intro u hu
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (B0 a η).mkQ (words a η u * B.lift f k) = 0
  rw [B.recover _ hf,hu,zero_smul]

def inWord (f : V K) (hf : f ∈ B.P) : B.W →ₗ[K] atZ a η f :=
  (B.lift f).codRestrict _ (B.at_center f hf)

theorem lift_zero (f : V K) (hf : f ∈ B.P) (fn : f ≠ 0)
    (k : B.W) (h : B.lift f k ∈ fullZ a η) : k = 0 := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  have mem := mem_conductor.mp h _ (words_mem a η u)
  have e : (B0 a η).mkQ (words a η u * B.lift f k) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr mem
  rw [B.recover _ hf,dotProduct_comm,hu,one_smul] at e
  exact Subtype.ext e

def panel : V K →ₗ[K] V K →ₗ[K] V K →ₗ[K] B.W →ₗ[K] V K where
  toFun f :=
    { toFun := fun u =>
        { toFun := fun s => (vecMulBilin K K s).comp (((block a η).flip u).comp (B.lift f))
          map_add' := by intros;rw [map_add,LinearMap.add_comp]
          map_smul' := by intros;rw [map_smul,LinearMap.smul_comp,RingHom.id_apply] }
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro s
        apply LinearMap.ext
        intro k
        change s ᵥ* block a η (B.lift f k) (u+v) =
          s ᵥ* block a η (B.lift f k) u + s ᵥ* block a η (B.lift f k) v
        rw [map_add,vecMul_add]
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro s
        apply LinearMap.ext
        intro k
        change s ᵥ* block a η (B.lift f k) (c • u) = c • (s ᵥ* block a η (B.lift f k) u)
        rw [map_smul,vecMul_smul] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro k
    change s ᵥ* block a η (B.lift (f+g) k) u =
      s ᵥ* block a η (B.lift f k) u + s ᵥ* block a η (B.lift g k) u
    rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,vecMul_add]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro s
    apply LinearMap.ext
    intro k
    change s ᵥ* block a η (B.lift (c • f) k) u = c • (s ᵥ* block a η (B.lift f k) u)
    rw [map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,vecMul_smul]

theorem at_r (f : V K) (hf : f ∈ B.P) :
    f ⬝ᵥ B.r = 0 := (dotProduct_comm _ _).trans hf

end Incidence
end
end Moving39
