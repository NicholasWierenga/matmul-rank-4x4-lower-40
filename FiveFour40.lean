module

public import FiveBlocked40
public import FiveChart40

@[expose] public section

/-! A full conductor of dimension five identifies each projected
conductor with the full one. The fixed hyperplane contradiction
therefore excludes four full physical values. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Planes FiveFour
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem five_blocks (A : Data a η S 5)
    (full : finrank K (fullZ a η) = 5) (hi : finrank K (planeValues a η) = 4)
    {b f : V K} (bn : b ≠ 0) (hf : f ∈ S) (wide : RegularAt a η f) :
    ∃ (c : I → Kˣ) (J : Chart K) (R : Test K), BlockedChart a η f b (lineOf (response a η) b) c J R := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.win.center _ hf
  have dim := (projected_dimension _ _ _ _ _ _ rd fn).trans (A.win.dim f hf)
  have sur : Function.Surjective (embed a η c J) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (full.trans dim.symm)).mp
    intro z w he
    exact Subtype.ext ((coordinateScale c).injective (congrArg Subtype.val he))
  have eq (u : P3 K) : blocked (family (a.rescale c) η J) u = (response a η (u ᵥ* J)).ker := by
    ext x
    rw [mem_blocked,LinearMap.mem_ker]
    constructor
    · intro kill
      apply LinearMap.ext
      intro z
      have h := congrArg Subtype.val (kill (embed a η c J z))
      change x ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at h
      rw [compare_realize] at h
      exact h
    intro h w
    obtain ⟨z,rfl⟩ := sur w
    apply Subtype.ext
    change x ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0
    rw [compare_realize]
    exact DFunLike.congr_fun h z
  refine ⟨c,J,R,rd,?_,?_,?_⟩
  · intro u un
    rw [eq]
    have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
    have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
    exact wide _ vn hv
  · intro u hu
    rw [eq]
    exact hu
  by_contra! bad
  apply proper_block fn wide hi bn
  rw [← chart_image f fn J R rd.core.hR rd.hf]
  rintro _ ⟨u,rfl⟩
  exact (eq u).le (bad u)

theorem no_five_four (A : Data a η S 5) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 5) (hi : finrank K (planeValues a η) = 4)
    (low : finrank K (dualTest a η).range ≤ 25) : False := by
  obtain ⟨T,op,ne,sub,wide⟩ := five_chart A rect full hi low
  obtain ⟨b,bn,big⟩ := fixed_block A rect low op ne sub wide
  obtain ⟨f,hf⟩ := (show T.Nonempty from ne)
  have d := (block_dim (A.win.center _ (sub hf)).1 (wide f hf) hi bn big).1
  exact no_five_blocked A rect low T op ne sub _ d b bn
    (fun g hg => five_blocks A full hi bn (sub hg) (wide g hg))

end
end Length39
#print axioms Length39.no_five_four
