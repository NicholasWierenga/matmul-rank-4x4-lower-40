module

public import FourFull

@[expose] public section

/-! The three-dimensional analogue of the rank-two evaluation
argument excludes commuting three-spaces of order three when
every nonzero member has rank at least two. -/
namespace Five39
open Module Rank38 MMRank Projection44
noncomputable section
variable {K U X : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

omit [FiniteDimensional K U] in
theorem common_set (A : U →ₗ[K] End K X)
    (comm : ∀ u v x, A u (A v x) = A v (A u x))
    (s : Finset U) (nz : Nontrivial X) :
    ∃ W : Submodule K X, W ≠ ⊥ ∧ (∀ v x, x ∈ W → A v x ∈ W) ∧
      ∀ u ∈ s, ∃ c : K, ∀ x ∈ W, A u x = c • x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,top_ne_bot,fun _ _ _ => trivial,by simp⟩
  | @insert u s _ ih =>
    obtain ⟨W,nz,stable,eigs⟩ := ih
    let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr nz
    let B : End K W := (A u).restrict (stable u)
    obtain ⟨c,hc⟩ := B.exists_eigenvalue
    obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
    let D := W ⊓ (A u).eigenspace c
    have xn : x.val ≠ 0 := fun e => hx.2 (Subtype.ext e)
    have mem : x.val ∈ D :=
      ⟨x.property,End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul)⟩
    refine ⟨D,D.ne_bot_iff.mpr ⟨_,mem,xn⟩,?_,?_⟩
    · intro v y hy
      exact ⟨stable v y hy.1,End.mem_eigenspace_iff.mpr
        (by rw [comm,End.mem_eigenspace_iff.mp hy.2,map_smul])⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact ⟨c,fun _ hy => End.mem_eigenspace_iff.mp hy.2⟩
    obtain ⟨r,hr⟩ := eigs _ h
    exact ⟨r,fun _ hy => hr _ hy.1⟩

theorem common_row (A : U →ₗ[K] End K X)
    (comm : ∀ u v x, A u (A v x) = A v (A u x))
    (nz : Nontrivial X) :
    ∃ x : X, x ≠ 0 ∧ (A.flip x).range ≤ Submodule.span K {x} := by
  classical
  let b := Module.finBasis K U
  let t := Finset.univ.image b
  obtain ⟨W,hW,_,eigs⟩ := common_set A comm t nz
  obtain ⟨x,hx,xn⟩ := W.ne_bot_iff.mp hW
  refine ⟨x,xn,?_⟩
  rintro _ ⟨u,rfl⟩
  have sub : Submodule.span K (Set.range b) ≤ (Submodule.span K {x}).comap (A.flip x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨r,hr⟩ := eigs (b i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact Submodule.mem_span_singleton.mpr ⟨r,(hr x hx).symm⟩
  rw [b.span_eq] at sub
  exact sub (show u ∈ (⊤ : Submodule K U) from trivial)

theorem commuting_pencil (A : U →ₗ[K] End K X)
    (comm : ∀ u v x, A u (A v x) = A v (A u x))
    (ud : 3 ≤ finrank K U) (xd : 2 ≤ finrank K X)
    (wide : ∀ u, u ≠ 0 → finrank K X ≤ finrank K (A u).range + 1) : False := by
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K X)
  obtain ⟨x,xn,sub⟩ := common_row A comm inferInstance
  have lim := Submodule.finrank_mono sub
  rw [finrank_span_singleton xn] at lim
  let L := (A.flip x).ker
  have le : 2 ≤ finrank K L := by
    have h := (A.flip x).finrank_range_add_finrank_ker
    unfold L
    omega
  have ne : L ≠ ⊥ := fun he => by rw [he,finrank_bot] at le;omega
  obtain ⟨v,hv,vn⟩ := L.ne_bot_iff.mp ne
  have out : ¬ L ≤ Submodule.span K {v} := by
    intro h
    have c := le.trans (Submodule.finrank_mono h)
    rw [finrank_span_singleton vn] at c
    contradiction
  obtain ⟨w,hw,wt⟩ := Set.not_subset.mp out
  obtain ⟨y,yn,s,t,nz,e⟩ := second_kernel (A v) (A w) (comm _ _) (by omega) x xn hv hw
  let u := s • v + t • w
  have un : u ≠ 0 := by
    intro h
    by_cases ht : t = 0
    · unfold u at h
      rw [ht,zero_smul,add_zero] at h
      exact smul_ne_zero (nz.resolve_right (not_not.mpr ht)) vn h
    apply wt
    apply (Submodule.smul_mem_iff _ ht).mp
    rw [eq_neg_of_add_eq_zero_right h]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hx : A u x = 0 := L.add_mem (L.smul_mem s hv) (L.smul_mem t hw)
  have hy : A u y = 0 := by
    unfold u
    rwa [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  have sub : Submodule.span K {x} ⊔ Submodule.span K {y} ≤ (A u).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
  have h := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton yn,finrank_span_singleton xn] at h
  have hi := (A u).finrank_range_add_finrank_ker
  have low := wide u un
  omega

end
end Five39
