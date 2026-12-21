module

public import FourValues

@[expose] public section

/-! Evaluation of the output combination after a multiplier. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}


abbrev answer (a : Square K I) (η u : V K) : (I → K) →ₗ[K] M4 K :=
  (gammaOut a).comp (LinearMap.mulLeft K (words a η u))

def quiet (a : Square K I) (η : V K) : Submodule K (I → K) :=
  ⨅ u : V K, (answer a η u).ker

theorem quiet_iff {x : I → K} : x ∈ quiet a η ↔ ∀ u : V K, answer a η u x = 0 :=
  Submodule.mem_iInf (fun u => (answer a η u).ker)

theorem base_quiet (prep : Prepared a η) : B0 a η ≤ quiet a η := by
  intro x hx
  exact quiet_iff.mpr (fun u => silent_product prep (Submodule.mul_mem_mul (words_mem _ _ u) hx))

theorem kill (prep : Prepared a η) {f : V K} {z : I → K}
    (hz : z ∈ fibre (globalDefect a η) f) (w u : V K) (hu : f ⬝ᵥ u = 0) :
    answer a η u (words a η w * z) = 0 := by
  have sub : words a η u * z ∈ B0 a η := (Submodule.Quotient.mk_eq_zero _).mp (hz _ hu)
  change gammaOut a (words a η u * (words a η w * z)) = 0
  rw [mul_left_comm]
  exact quiet_iff.mp (base_quiet prep sub) w

namespace Setting
variable (A : Setting a η S v)
theorem lift_in {f : V K} (hf : f ∈ S) {z : I → K} (hz : z ∈ fibre (globalDefect a η) f) :
    words a η v * z ∈ lifted a η S v :=
  ⟨z,fibre_in _ _ hf hz,rfl⟩

theorem control (D : Submodule K (I → K)) (base : B0 a η ≤ D)
    (all : ∀ f ∈ S, ∀ z ∈ fibre (globalDefect a η) f, words a η v * z ∈ D) :
    lifted a η S v ≤ D := by
  have h : pool a η S ≤ D.comap (LinearMap.mulLeft K (words a η v)) := by
    apply iSup_le
    exact fun f z hz => all f.val f.property z hz
  rintro x ⟨z,hz,e⟩
  have eq : (B0 a η).mkQ (words a η v * z) = (B0 a η).mkQ x := e
  have sub : x - words a η v * z ∈ B0 a η := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (x - words a η v * z) = 0
    rw [map_sub,eq,sub_self]
  exact (Submodule.sub_mem_iff_left D (show words a η v * z ∈ D from h hz)).mp (base sub)

include A

theorem control_out [Infinite K] (P : Submodule K (V K)) (dp : finrank K P ≤ 3)
    (D : Submodule K (I → K)) (base : B0 a η ≤ D)
    (all : ∀ f ∈ S, f ∉ P → ∀ z ∈ fibre (globalDefect a η) f, words a η v * z ∈ D) :
    lifted a η S v ≤ D := by
  obtain ⟨g,hg,out⟩ := Band.escape A.window.line A.window.live dp
  apply control D base
  intro f hf
  by_cases fp : f ∈ P
  · change fibre (globalDefect a η) f ≤ D.comap (LinearMap.mulLeft K (words a η v))
    apply A.band.specialize_many f hf g hg {0} (Set.finite_singleton _)
    intro t tn h
    have off : f+t • g ∉ P := fun e => out ((Submodule.smul_mem_iff P
      (show t ≠ 0 from tn)).mp ((Submodule.add_mem_iff_right P fp).mp e))
    exact all _ h off
  exact all _ hf fp

end Setting
end
end High39.Last
