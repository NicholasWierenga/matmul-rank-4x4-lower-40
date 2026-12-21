module

public import NoAnnihilator
public import PlaneAlternative

@[expose] public section

/-! A three-space mapping to one fixed line would produce a
nonzero second conductor element annihilating every projected row.
Thus all row readings have the same two-dimensional image. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38 Rank344

omit [Fintype I] in
theorem line_case {T : Type*} [AddCommGroup T] [Module K T] (P : P3 K →ₗ[K] V K →ₗ[K] T)
    (Y : Submodule K T) (L : Submodule K (V K)) (dl : finrank K L = 3)
    (same : ∀ u, u ≠ 0 → Y.comap (P u) = L)
    (C : Chart K) (sym : ∀ u v, P u (v ᵥ* C) = P v (u ᵥ* C)) :
    ∀ u v, P u (v ᵥ* C) ∈ Y := by
  let Q := L.mkQ.comp C.vecMulLinear
  have nz : Q.ker ≠ ⊥ := by
    intro he
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [Submodule.finrank_quotient,dl] at le
    simp at le
  obtain ⟨w,hw,wn⟩ := Q.ker.ne_bot_iff.mp nz
  have cw : w ᵥ* C ∈ L := (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp hw)
  have all (u : P3 K) (x : V K) (hx : x ∈ L) : P u x ∈ Y := by
    by_cases un : u = 0
    · rw [un,map_zero];exact Y.zero_mem
    exact (same u un).ge hx
  intro u v
  apply all
  rw [← same w wn]
  change P w (v ᵥ* C) ∈ Y
  rw [sym]
  exact all _ _ cw

variable (η : V K) (J : Chart K)

abbrev Output := Z3 a η J →ₗ[K] coordinateHyperplane η

def sightPlane (Y : Submodule K (Output a η J)) : Prop :=
  finrank K Y = 2 ∧ ∀ u : P3 K, (sight (family a η J) u).range ≤ Y

theorem projection_shape [IsAlgClosed K] (R : Test K) (f : V K)
    (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (safe : safeAmple (pts a η) J) (hz : 4 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (loss : no_plane a η J) :
    ∃ Y, sightPlane a η J Y := by
  let P := sight (family a η J)
  have free (s : V K) (kill : ∀ u, P u s = 0) : s = 0 := by
    by_contra hn
    apply no_common38 _ _ _ rd.nonzero R rd.core hr.le safe hz hd
      (Submodule.span K {s}) (finrank_span_singleton hn)
    intro u
    rw [Submodule.span_singleton_le_iff_mem,← sight_kernel]
    exact kill u
  have dim (u : P3 K) (un : u ≠ 0) : finrank K (P u).ker = 2 := by
    unfold P
    rw [sight_kernel]
    exact blocked_two _ _ _ _ _ rd hr safe hz hd loss u un
  let _ : AddCommGroup (Output a η J) := LinearMap.addCommGroup
  rcases plane_alternative (T:=Output a η J) P (by simp [V]) dim free with
    good | ⟨Y,dy,L,dl,same⟩
  · exact good
  obtain ⟨y,hy,yn⟩ := Y.ne_bot_iff.mp (fun h => by rw [h,finrank_bot] at dy;omega)
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    (by rw [dy,finrank_span_singleton yn])
  have nz : y.ker ≠ ⊥ := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    have ht := hyper_dim η rd.core.hη
    omega
  obtain ⟨z,hz',zn⟩ := y.ker.ne_bot_iff.mp nz
  exfalso
  apply zn
  apply nonvanish _ _ _ _ _ rd hr safe hz hd loss z
  intro C hc u v
  have sym (x t : P3 K) : P x (t ᵥ* C) = P t (x ᵥ* C) := by
    apply LinearMap.ext
    intro w
    have h := joint a η J rd.core.hη (show rowLinearEquiv C ∈ Projection44.H a η J from
      ⟨C,hc,rfl⟩)
    change family a η J w x (t ᵥ* C) = family a η J w t (x ᵥ* C)
    simpa only [rowLinearEquiv_apply,Matrix.vecMulLinear_apply] using h w x t
  have mem := line_case P Y L dl same C sym v u
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge mem)
  have zero : P v (u ᵥ* C) z = 0 := by rw [← hc,LinearMap.smul_apply,LinearMap.mem_ker.mp hz',smul_zero]
  exact congrArg Subtype.val zero

end
end Square39
