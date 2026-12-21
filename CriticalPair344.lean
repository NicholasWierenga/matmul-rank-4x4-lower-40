module

public import Exchange344
public import SmallImage344

@[expose] public section

/-! A first plane and a conductor of dimension at least four
force a minimal product of dimensions six, four, nine. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


structure Window (a : Rect K I) (η θ : V K) : Prop where
  nonzero : η ≠ 0
  out : θ ∉ Submodule.span K {η}
  live : ∀ i, active (first a η) i
  nz : ∀ x ∈ plane a η θ, ∀ b ∈ sharedB a η θ, x*b = 0 → x = 0 ∨ b = 0
  same : silent a η ⊓ silent a θ ≤ sharedB a η θ
  high : finrank K (silent a η) ≤ 13
  low : 4 ≤ finrank K (quiet a η θ)

variable (a : Rect K I) (η θ : V K)

abbrev mix := (silent a η).map (dualTest a θ)
abbrev product := plane a η θ * quiet a η θ

def family (y : I → K) : Family K :=
  (dualTest a θ).comp ((LinearMap.mulRight K y).comp (rectWord a θ))

theorem family_val (y : I → K) (v : Three K) :
    family a θ y v = dualTest a θ (rectWord a θ v * y) := rfl

theorem family_sym (y : I → K) (v w : Three K) :
    family a θ y v w = family a θ y w v := exchange a θ θ v w y

theorem family_into (y : I → K) (hy : y ∈ quiet a η θ) :
    (family a θ y).range ≤ mix a η θ := by
  rintro _ ⟨v,rfl⟩
  exact ⟨_,theta_silent a η θ y hy v,rfl⟩

variable {a η θ} (q : Window a η θ)
include q

theorem Window.quiet_nz :
    ∀ x ∈ plane a η θ, ∀ y ∈ quiet a η θ, x*y = 0 → x = 0 ∨ y = 0 :=
  Two.quiet_nz a η θ q.live q.nz

theorem Window.growth : 6 + finrank K (quiet a η θ) ≤ finrank K (product a η θ) + 1 := by
  have dx := plane_size a η θ q.nonzero q.out
  have nx := Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K (plane a η θ) by omega)
  have ny := Submodule.one_le_finrank_iff.mp ((show 1 ≤ 4 by decide).trans q.low)
  have h := coordinate_product_growth_of_noZeroDivisors _ _ nx ny q.quiet_nz
  rwa [dx] at h

theorem Window.small :
    diagonalSpace K ≤ mix a η θ ∧ finrank K (mix a η θ) ≤ 5 := by
  have eq := shared_diagonal a η θ q.nonzero q.out
  refine ⟨eq.ge.trans (Submodule.map_mono (silent_le a η)),?_⟩
  have b := on_subspace (K:=K) (X:=I → K) (Y:=Double K) (dualTest a θ)
    (rectB a η) (silent a η) (silent_le a η)
  rw [rectB_size a η q.nonzero,eq,show finrank K (diagonal K).range = 4 from diag_size] at b
  have h := q.high
  unfold mix
  omega

theorem Window.rank (y : I → K) (hy : y ∈ quiet a η θ) (v : Three K) :
    finrank K (family a θ y v).range ≤ 1 :=
  symmetric_rank q.small.1 q.small.2 _ (family_into a η θ y hy) (family_sym a θ y) v

theorem Window.nonzero_family :
    ∃ y ∈ quiet a η θ, ∃ v, family a θ y v ≠ 0 := by
  by_contra! zero
  have sub : product a η θ ≤ sharedB a η θ := by
    apply le_trans _ q.same
    apply le_inf (plane_silent a η θ)
    apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨v,rfl⟩ := hs
    rw [add_mul]
    exact Submodule.add_mem _ (silent_le a θ ((mem_conductor.mp hy _ hr).2))
      (LinearMap.mem_ker.mpr (zero y hy v))
  have h := Submodule.finrank_mono sub
  rw [common_size a η θ q.nonzero q.out] at h
  have g := q.growth
  have d := q.low
  omega

theorem Window.lies_on (y : I → K) (hy : y ∈ quiet a η θ) (v : Three K)
    (nt : family a θ y v ≠ 0) :
    (product a η θ).map (dualTest a θ) ≤ Submodule.span K {family a θ y v} := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.mul_le.mpr
  intro x hx z hz
  obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,rfl⟩ := hs
  have zero := LinearMap.mem_ker.mp (silent_le a θ ((mem_conductor.mp hz _ hr).2))
  change dualTest a θ ((r + rectWord a θ w) * z) ∈ Submodule.span K {family a θ y v}
  rw [add_mul,map_add,zero,zero_add]
  exact one_read q.small.1 q.small.2 _ _
    (family_into a η θ y hy ⟨v,rfl⟩) (family_into a η θ z hz ⟨w,rfl⟩)
    (q.rank y hy v) (q.rank z hz w) nt

end
end Rect33.Two

#print axioms Rect33.Two.Window.lies_on

