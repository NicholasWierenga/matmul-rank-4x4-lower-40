module

public import OrbitPre344
public import Mathlib.Tactic.Module

@[expose] public section

/-! The first four translates of the predecessor form a direct
sum. Remove one linear factor at each step. Repeated eigenvalues
do not need a separate case. -/
namespace Rect33.Orbit
open Module
noncomputable section
variable {K W F : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]

variable {X : End K W} {b : W} {J : Submodule K (F →ₗ[K] W)}
variable [IsAlgClosed K] (m : Missing X b J)
include m

omit [FiniteDimensional K F] in
theorem peel {L : Submodule K W} {c : K} (inside : L ≤ (minus X c).range)
    (d : finrank K (minus X c).range = 3)
    {u v : F →ₗ[K] W} (into : u.range ≤ L)
    (hv : u - (shift X v - c • v) ∈ pred X J) :
    v.range ≤ L.comap (minus X c) := by
  have eq : u - (shift X v - c • v) = 0 := by
    apply pre_clear m _ (ray_stable c) d.le _ hv
    rintro _ ⟨x,rfl⟩
    exact (minus X c).range.sub_mem (inside (into ⟨x,rfl⟩)) ⟨v x,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact into ⟨x,DFunLike.congr_fun (sub_eq_zero.mp eq) x⟩

omit [FiniteDimensional K F] in
theorem pair_top {L : Submodule K W} (s : Stable X L) (d : finrank K L ≤ 2)
    {u v : F →ₗ[K] W} (hu : u ∈ pred X J) (hv : v ∈ pred X J)
    (into : (u + shift X v).range ≤ L) : v = 0 := by
  obtain ⟨c,hc,dc⟩ := cover m.toCyclic L s (by omega)
  have small := pre_dim m.toCyclic L c
  apply pre_clear m _ (pre_stable s c) (by omega) _ hv
  apply peel m hc dc into
  rw [show u + shift X v - (shift X v - c • v) = u + c • v by abel]
  exact Submodule.add_mem _ hu (Submodule.smul_mem _ c hv)

omit [FiniteDimensional K F] in
theorem triple_top {L : Submodule K W} (s : Stable X L) (d : finrank K L ≤ 1)
    {u v w : F →ₗ[K] W} (hu : u ∈ pred X J) (hv : v ∈ pred X J) (hw : w ∈ pred X J)
    (into : (u + shift X (v + shift X w)).range ≤ L) : w = 0 := by
  obtain ⟨c,hc,dc⟩ := cover m.toCyclic L s (by omega)
  have small := pre_dim m.toCyclic L c
  let q := v + c • w
  have hq : q ∈ pred X J := Submodule.add_mem _ hv (Submodule.smul_mem _ c hw)
  apply pair_top m (pre_stable s c) (by omega) hq hw
  apply peel m hc dc into
  have eq : u + shift X (v + shift X w) -
      (shift X (q + shift X w) - c • (q + shift X w)) = u + c • q := by
    unfold q
    simp only [map_add,map_smul]
    module
  rw [eq]
  exact Submodule.add_mem _ hu (Submodule.smul_mem _ c hq)

omit [FiniteDimensional K F] in
theorem four_top {u v w x : F →ₗ[K] W}
    (hu : u ∈ pred X J) (hv : v ∈ pred X J) (hw : w ∈ pred X J) (hx : x ∈ pred X J)
    (eq : u + shift X (v + shift X (w + shift X x)) = 0) : x = 0 := by
  have s : Stable X ⊥ := by intro x hx;rw [Submodule.mem_bot] at hx;rw [hx,map_zero];exact Submodule.zero_mem _
  obtain ⟨c,hc,dc⟩ := cover m.toCyclic ⊥ s (by rw [finrank_bot];omega)
  have small := pre_dim m.toCyclic ⊥ c
  rw [finrank_bot] at small
  let p := w + c • x
  let q := v + c • p
  have hp : p ∈ pred X J := Submodule.add_mem _ hw (Submodule.smul_mem _ c hx)
  have hq : q ∈ pred X J := Submodule.add_mem _ hv (Submodule.smul_mem _ c hp)
  apply triple_top m (pre_stable s c) (by omega) hq hp hx
  apply peel m hc dc (le_of_eq (LinearMap.range_eq_bot.mpr eq))
  have e : u + shift X (v + shift X (w + shift X x)) -
      (shift X (q + shift X (p + shift X x)) - c • (q + shift X (p + shift X x))) = u + c • q := by
    unfold q p
    simp only [map_add,map_smul]
    module
  rw [e]
  exact Submodule.add_mem _ hu (Submodule.smul_mem _ c hq)

end
end Rect33.Orbit
#print axioms Rect33.Orbit.four_top
