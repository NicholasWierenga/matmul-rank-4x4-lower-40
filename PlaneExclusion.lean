module

public import PlaneCoordinates
public import PlaneEquality
public import PointBudget
public import SmallConductor

@[expose] public section

/-! Small second conductors exclude a plane in the kernel of every
nonzero projected symmetric family. In particular the second
dimension is never smaller than three. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (R : Test K) (f : V K)
variable [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38)
include rd hr

theorem no_equality (M : Submodule K (I → K)) (sub : M ≤ M3 a η J)
    (dim : finrank K M = 2) (live : ∀ i, active M i)
    (low : 12 ≤ finrank K (conductor a.toCoefficients.gamma.range M))
    (upper : finrank K (M * conductor a.toCoefficients.gamma.range M) ≤ 12) : False := by
  let D := conductor a.toCoefficients.gamma.range M
  let E := M*D
  obtain ⟨x,hx,_,nz⟩ := live_element M Set.univ (by omega) (fun i _ => live i)
  have hn (i) := nz i (Set.mem_univ i)
  have hi : Function.Injective ((LinearMap.mulLeft K x).domRestrict D) := by
    intro y z e
    exact Subtype.ext (funext fun i => mul_left_cancel₀ (hn i) (congrFun e i))
  have eq : D.map (LinearMap.mulLeft K x) = E := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨d,hd,rfl⟩
      exact Submodule.mul_mem_mul hx hd
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi]
    exact upper.trans low
  let Q := M.map (LinearMap.mulLeft K x⁻¹)
  have one : (1 : I → K) ∈ Q := by
    refine ⟨x,hx,funext ?_⟩
    intro i
    exact inv_mul_cancel₀ (hn i)
  have inv : Q * E ≤ E := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨m,hm,rfl⟩ y hy
    obtain ⟨d,hd,rfl⟩ := eq.ge hy
    have ee : x⁻¹ * m * (x*d) = m*d := by
      funext i
      change ((x i)⁻¹ * m i) * (x i * d i) = m i * d i
      rw [mul_mul_mul_comm,inv_mul_cancel₀ (hn i),one_mul]
    change x⁻¹*m*(x*d) ∈ E
    rw [ee]
    exact Submodule.mul_mem_mul hm hd
  have cap := point_budget a M Q E η J R f rd hr sub dim x⁻¹
    (fun i => inv_ne_zero (hn i)) rfl one inv (mul_conductor_le _ _)
  have size : finrank K D = finrank K E := by
    rw [← eq,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi]
  change 12 ≤ finrank K D at low
  omega

theorem lost_plane (hz : finrank K (Z3 a η J) ≤ 3)
    (d : D3 a η J) (hd : d ≠ 0) (u v : P3 K) (ind : Independent u v)
    (hu : raw a η J d u = 0) (hv : raw a η J d v = 0) : False := by
  obtain ⟨eq,om⟩ := plane_equality _ _ _ _ _ _ rd hr hz hd u v ind hu hv
  have dim := M2_dim a η J u v ind
    (word_injective _ _ _ rd.core.hη (rows_inj _ _ rd.core.hR))
  have live (i : I) : active (M2 a η J u v) i := by
    by_contra hn
    have hx : word a η J u i = 0 := by_contra (fun h =>
      hn ⟨_,Submodule.subset_span (by simp),h⟩)
    have hy : word a η J v i = 0 := by_contra (fun h =>
      hn ⟨_,Submodule.subset_span (by simp),h⟩)
    have h : i ∈ omitted a η J u v := ⟨hx,hy⟩
    rw [om] at h
    exact h
  obtain ⟨t,sl⟩ := slice_exists a η J u v rd.core.h1 ind
  have lo := plane_estimate38 a η J u v t sl R rd.core hr hz
  have lower : 12 ≤ finrank K (D2 a η J u v) := by omega
  have high := plane_product a η J u v R rd.core ind eq.le
  exact no_equality a η J R f rd hr _ (plane_sub _ _ _ _ _) dim live lower high

theorem no_plane_small (hz : finrank K (Z3 a η J) ≤ 3) : no_plane a η J := by
  intro d hd
  by_contra! h
  have hdim := (Y a η J d).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at hdim
  obtain ⟨u,hu,v,hv,ind⟩ := independent_in _ (by omega : 2 ≤ finrank K (Y a η J d).ker)
  exact lost_plane a η J R f rd hr hz d hd u v ind (congrArg Subtype.val (LinearMap.mem_ker.mp hu))
    (congrArg Subtype.val (LinearMap.mem_ker.mp hv))

theorem at_least_three : 3 ≤ finrank K (Z3 a η J) := by
  by_contra! small
  have h := small_dimensions _ _ _ _ _ rd hr small.le (no_plane_small _ _ _ _ _ rd hr small.le)
  exact small.ne h.1

end
end Square39

#print axioms Square39.at_least_three
