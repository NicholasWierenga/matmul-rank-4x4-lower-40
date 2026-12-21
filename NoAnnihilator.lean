module

public import QuadraticRead
public import DimensionsFive

@[expose] public section

/-! No nonzero second conductor element can vanish on every
projected first row. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K)

def killsProjected (z : Z3 a η J) : Prop :=
  ∀ C ∈ projected a η J, ∀ u v, (u ᵥ* C) ᵥ* second a η J z v = 0

theorem unseen_lower (R : Test K) (fr : Frame a η J R) (z : Z3 a η J)
    (kill : killsProjected a η J z) :
    12 + 3 * finrank K (projected a η J) ≤ finrank K (unseen a η J z) := by
  apply test_lower η _ _ fr.hη
  · intro C
    refine ⟨all_separated a η J R fr.hR C,?_⟩
    change separableMap matrixTracePairing η C ∈ ⨅ u, ⨅ v, (quadratic a η J z u v).ker
    rw [Submodule.mem_iInf]
    intro u
    rw [Submodule.mem_iInf]
    intro v
    rw [LinearMap.mem_ker,quadratic_value,sep_row,vecMulVec_mul,trace_vecMulVec]
    have h : η ⬝ᵥ ((u ᵥ* C) ᵥ* second a η J z v) = 0 :=
      (mem_matricesInto _ _).mp (second_into a η J z v) ⟨_,rfl⟩
    simpa [dotProduct_comm] using h
  · intro C hc θ
    refine ⟨all_directions _ _ _ fr.hη C hc θ,?_⟩
    change separableMap matrixTracePairing θ C ∈ ⨅ u, ⨅ v, (quadratic a η J z u v).ker
    rw [Submodule.mem_iInf]
    intro u
    rw [Submodule.mem_iInf]
    intro v
    rw [LinearMap.mem_ker,quadratic_value,sep_row,vecMulVec_mul,kill C hc u v,
      vecMulVec_zero,trace_zero]

theorem nonvanish [IsAlgClosed K] (R : Test K) (f : V K)
    (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (safe : safeAmple (pts a η) J) (hz : 4 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (loss : no_plane a η J)
    (z : Z3 a η J) (kill : killsProjected a η J z) : z = 0 := by
  by_contra nz
  have hi := unseen_extra a η J z R rd.core safe nz
  have lo := unseen_lower a η J R rd.core z kill
  have five := five_projected a η J R f rd hr safe hz hd loss
  have sum := extra_budget a η J R f rd hr
  have cap := (size_bound a η J rd.nonzero R rd.core hr).2.1
  have d3 : finrank K (Rank344.D a η) = 3 := by omega
  obtain ⟨u,_,onto⟩ := row_surjective a η J R f rd hr d3 (if_maximal a η J R f rd hr d3)
  have all (v : P3 K) : family a η J z v = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨C,rfl⟩ := onto x
    apply Subtype.ext
    exact kill _ C.property u v
  obtain ⟨v,vn⟩ := exists_ne (0 : P3 K)
  have fr := rd.core
  exact nz ((family_nz _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz z v (all v)).resolve_right vn)

end
end Square39
