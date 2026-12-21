module

public import LargeLabel

@[expose] public section

/-! At nine dimensions a family killed by a fixed row fills every
matrix killing that row and the normalizing column. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)
open Rank38

omit [Fintype I] in
theorem block_fill {Z : Type*} [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (hη : η ≠ 0) (T : Z →ₗ[K] M4 K) (inj : Function.Injective T)
    (mem : ∀ z, T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η))
    (s : V K) (hs : s ≠ 0) (hz : ∀ z, s ᵥ* T z = 0) (hd : 9 ≤ finrank K Z)
    (x y : V K) (hx : s ⬝ᵥ x = 0) (hy : η ⬝ᵥ y = 0) :
    vecMulVec x y ∈ T.range := by
  let F := matricesInto (S := Fin 4) (coordinateHyperplane η)
  let W := F ⊓ (vecMulBilin K K s).ker
  have le : T.range ≤ W := by
    rintro _ ⟨z,rfl⟩
    exact ⟨mem z,hz z⟩
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=M4 K) W
  have cap := block_cap (Z:=↥W) η hη W.subtype W.subtype_injective
    (fun z => z.property.1) s hs (fun z => z.property.2)
  have eq := Submodule.eq_of_le_of_finrank_le le
    (by rw [LinearMap.finrank_range_of_inj inj];exact cap.trans hd)
  rw [eq]
  constructor
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨r,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hy
  · change s ᵥ* vecMulVec x y = 0
    rw [vecMul_vecMulVec,hx,zero_smul]

theorem no_broad_block (R : Test K) (fr : Frame a η J R) (i : I) (big : broad (a.V i))
    (s : V K) (hs : s ≠ 0)
    (kill : ∀ x y : V K, s ⬝ᵥ x = 0 → η ⬝ᵥ y = 0 →
      a.toCoefficients.beta (vecMulVec x y) i = 0) : False := by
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
  apply big s hs
  intro x hx
  have mem : T x ∈ L := sub ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  change T x = 0
  by_cases he : c = 0
  · rw [← hc,he,zero_smul]
  exact (avoid ((Submodule.smul_mem_iff _ he).mp (by rw [hc]; exact ⟨x,rfl⟩))).elim

end
end Square39
