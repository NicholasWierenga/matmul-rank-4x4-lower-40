module

public import ActivePlane
public import BlockedTwo

@[expose] public section

/-! A fixed two-dimensional row image would force a common blocked
vector by reciprocity. -/
namespace Square39
open MMRank Module Projection44 Rank344 Rank38
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (M : U →ₗ[K] X →ₗ[K] S)

variable (joint : ∀ x, M.flip x ∈ jointSymmetrizer B)
variable (inj : Function.Injective M.flip)
variable (free : ∀ L : Submodule K S, finrank K L = 1 → ¬∀ u, L ≤ blocked B u)

include joint inj free

theorem no_constant [Infinite K] (du : finrank K U = 3)
    (ker : ∀ u : U, u ≠ 0 → finrank K (M u).ker = 2) : 5 ≤ finrank K X := by
  by_contra! small
  let _ : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K U)
  obtain ⟨w,wn⟩ := exists_ne (0 : U)
  obtain ⟨dim,same⟩ := constant_range B M joint inj free (by omega) ker w wn
  let L := (M w).range
  have sub (v : U) (x : X) : M v x ∈ L := by
    by_cases vn : v = 0
    · rw [vn,map_zero];exact L.zero_mem
    exact (same _ vn).le ⟨_,rfl⟩
  have nb : L ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by unfold L;omega)
  obtain ⟨s,hs,sn⟩ := L.ne_bot_iff.mp nb
  apply free (Submodule.span K {s}) (finrank_span_singleton sn)
  intro v
  rw [Submodule.span_singleton_le_iff_mem,mem_blocked]
  intro z
  by_contra h
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem
    (show B z v s ∉ (⊥ : Submodule K F) from h)
  let T : U →ₗ[K] L →ₗ[K] K :=
    { toFun := fun u => φ.comp ((B z u).domRestrict L)
      map_add' := by
        intro u t
        apply LinearMap.ext
        intro r
        change φ (B z (u+t) r.val) = φ (B z u r.val) + φ (B z t r.val)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro r
        change φ (B z (c • u) r.val) = c • φ (B z u r.val)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have nz : T.ker ≠ ⊥ := by
    intro ht
    have he := T.finrank_range_add_finrank_ker
    rw [ht,finrank_bot,du] at he
    have hi := T.range.finrank_le
    rw [finrank_linearMap,finrank_self,show finrank K L = 2 from dim] at hi
    omega
  obtain ⟨t,ht,tn⟩ := T.ker.ne_bot_iff.mp nz
  obtain ⟨x,hx⟩ := (same t tn).ge hs
  apply hφ
  rw [← hx]
  have e : B z v (M t x) = B z t (M v x) := joint x z v t
  rw [e]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp ht) (⟨_,sub v x⟩ : L)

end
end Square39

namespace Square39
open Matrix Module MMRank Projection44 Rank38
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]

theorem five_projected (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (f : V K) (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (safe : safeAmple (pts a η) J) (hz : 4 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (loss : no_plane a η J) :
    5 ≤ finrank K (projected a η J) := by
  by_contra! small
  have high := no_constant (family a η J) (evaluatedRows a η J)
    (fun C => joint a η J rd.core.hη (show rowLinearEquiv C.val ∈ H a η J from
      ⟨C.val,C.property,rfl⟩))
    (fun _ _ he => Subtype.ext (rowLinearEquiv.injective he))
    (no_common38 _ _ _ rd.nonzero R rd.core hr.le safe hz hd) (by simp [P3])
    (by
      intro u un
      rw [evaluatedRows_apply]
      exact small_kernel _ _ _ _ _ rd hr hd loss (by omega) _ un)
  exact small.not_ge high

end
end Square39
