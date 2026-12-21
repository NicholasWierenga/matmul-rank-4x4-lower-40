module

public import DualColumns

@[expose] public section

/-! A one-dimensional column family would supply every product
of a fixed injective column map with a row killing η. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

theorem factored_family (R : Test K) (fr : Frame a η J R)
    (hz : finrank K (Z3 a η J) = 3) (D : ColMap K) (hi : Function.Injective D)
    (span : ∀ z x, column a η J z x ∈ Submodule.span K {D}) :
    ∀ y ∈ coordinateHyperplane η, ∃ z, ∀ u, second a η J z u = vecMulVec (D u) y := by
  obtain ⟨u,hn⟩ := exists_ne (0 : P3 K)
  have ne : D u ≠ 0 := fun e => hn (hi (e.trans (map_zero D).symm))
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ ne
  let F : Z3 a η J →ₗ[K] coordinateHyperplane η :=
    (LinearMap.applyₗ r).comp ((family a η J).flip u)
  have eq (z : Z3 a η J) (v : P3 K) : second a η J z v = vecMulVec (D v) (F z).val := by
    apply Rank38.matrix_ext
    intro x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (span z x)
    have e (w : P3 K) : second a η J z w *ᵥ x = c • D w :=
      DFunLike.congr_fun hc.symm w
    have p : (F z).val ⬝ᵥ x = c := by
      change (r ᵥ* second a η J z u) ⬝ᵥ x = c
      rw [← dotProduct_mulVec,e,dotProduct_smul,hr,smul_eq_mul,mul_one]
    rw [vecMulVec_mulVec,op_smul_eq_smul,e,p]
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z h
    have e : family a η J z u = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change v ᵥ* second a η J z u = 0
      rw [eq,h,Submodule.coe_zero,vecMulVec_zero,vecMul_zero]
    exact (family_nz a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz z u e).resolve_right hn
  have dim : finrank K (Z3 a η J) = finrank K (coordinateHyperplane η) := by
    have h := hyper_dim η fr.hη
    omega
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  intro y hy
  obtain ⟨z,hz⟩ := sur ⟨y,hy⟩
  exact ⟨z,fun v => by rw [eq,hz]⟩

theorem kills_columns (R : Test K) (fr : Frame a η J R)
    (hz : finrank K (Z3 a η J) = 3) (D : ColMap K) (hi : Function.Injective D)
    (span : ∀ z x, column a η J z x ∈ Submodule.span K {D}) (i : I) :
    ∀ u, word a η J u i = 0 → a.V i *ᵥ D u = 0 := by
  let f := (LinearMap.proj i).comp (word a η J)
  let T := (a.V i).mulVecLin.comp D
  let L := Submodule.span K {η}
  have sub : f.ker.map T ≤ L := by
    rintro _ ⟨u,hu,rfl⟩
    unfold L
    rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
    intro y hy
    have hη : η ⬝ᵥ y = 0 := hy _ (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨z,hz⟩ := factored_family a η J R fr hz D hi span y hη
    have h := congrFun (beta_second a η J z u) i
    change trace (a.V i * second a η J z u) = word a η J u i * z.val i at h
    rw [hz,show word a η J u i = 0 from hu,zero_mul,mul_vecMulVec,trace_vecMulVec] at h
    change y ⬝ᵥ (a.V i *ᵥ D u) = 0
    rw [dotProduct_comm]
    exact h
  have avoid : η ∉ (a.V i).mulVecLin.range := by
    intro h
    have inj : Function.Injective (T.domRestrict f.ker) := fun _ _ e =>
      Subtype.ext (hi (fr.hreg i h e))
    have le := Submodule.finrank_mono sub
    unfold L at le
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,
      finrank_span_singleton fr.hη] at le
    have sz := f.finrank_range_add_finrank_ker
    have hi' := f.range.finrank_le
    rw [finrank_self] at hi'
    rw [show finrank K (P3 K) = 3 by simp [P3]] at sz
    omega
  intro u hu
  have mem : a.V i *ᵥ D u ∈ L := sub ⟨u,hu,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  by_cases he : c = 0
  · rw [← hc,he,zero_smul]
  exact (avoid ((Submodule.smul_mem_iff _ he).mp (by rw [hc]; exact ⟨D u,rfl⟩))).elim

end
end Square39
