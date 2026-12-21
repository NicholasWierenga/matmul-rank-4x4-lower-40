module

public import FiveRequired

@[expose] public section

/-! A saturated blocked row controls the same row line of every
coefficient whose coordinate vanishes there. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

theorem blocked_formula (R : Test K) (fr : Frame a η J R) (i : I)
    (s : V K) (hs : s ≠ 0)
    (kill : ∀ x y : V K, s ⬝ᵥ x = 0 → η ⬝ᵥ y = 0 →
      a.toCoefficients.beta (vecMulVec x y) i = 0) : ∀ x : V K, s ⬝ᵥ x = 0 → a.V i *ᵥ x = 0 := by
  let L := Submodule.span K {η}
  let T := (a.V i).mulVecLin
  let M := coordinateHyperplane s
  have sub : M.map T ≤ L := by
    rintro _ ⟨x,hx,rfl⟩
    unfold L
    rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
    intro y hy
    have h := kill x y hx (hy _ (Submodule.subset_span (Set.mem_singleton _)))
    change trace (a.V i * vecMulVec x y) = 0 at h
    rw [mul_vecMulVec,trace_vecMulVec] at h
    change y ⬝ᵥ (a.V i *ᵥ x) = 0
    rw [dotProduct_comm]
    exact h
  have avoid : η ∉ T.range := by
    intro h
    have inj : Function.Injective (T.domRestrict M) := fun _ _ e =>
      Subtype.ext (fr.hreg i h e)
    have le := Submodule.finrank_mono sub
    unfold L at le
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,
      finrank_span_singleton fr.hη] at le
    have dim : finrank K M + 1 = 4 := hyper_dim s hs
    omega
  intro x hx
  have mem : T x ∈ L := sub ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  change T x = 0
  by_cases he : c = 0
  · rw [← hc,he,zero_smul]
  exact (avoid ((Submodule.smul_mem_iff _ he).mp (by rw [hc]; exact ⟨x,rfl⟩))).elim

theorem blocked_label (R : Test K) (fr : Frame a η J R) (i : I)
    (s : V K) (hs : s ≠ 0)
    (kill : ∀ x y : V K, s ⬝ᵥ x = 0 → η ⬝ᵥ y = 0 →
      a.toCoefficients.beta (vecMulVec x y) i = 0) :
    a.V i ∈ matricesInto (S := Fin 4) (Submodule.span K {s}) := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  apply line_of_kill
  intro x hx
  rw [vecMulLinear_apply,dotProduct_comm,← dotProduct_mulVec,
    blocked_formula _ _ _ R fr i s hs kill x ((dotProduct_comm _ _).trans hx),dotProduct_zero]

end
end Five39
