module

public import TransposePencil

@[expose] public section

/-! A regular pencil leaves no proper invariant subspace containing
the initial direction. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

theorem invariant_top [IsAlgClosed K] (d e : RowMap K) (reg : rowRegular d e)
    (A : End K (P3 K)) (F : Submodule K (P3 K))
    (fixed : ∀ p ∈ F, A p ∈ F) (move : ∀ x, e x - A (d x) ∈ F) : F = ⊤ := by
  by_contra hn
  obtain ⟨p,_,hp⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  obtain ⟨φ,hφ,hs⟩ := Submodule.exists_le_ker_of_notMem hp
  let G : Submodule K (P3 K →ₗ[K] K) :=
    { carrier := {g | ∀ y ∈ F, g y = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro a b ha hb y hy
        rw [LinearMap.add_apply,ha y hy,hb y hy,add_zero]
      smul_mem' := by
        intro c a ha y hy
        rw [LinearMap.smul_apply,ha y hy,smul_zero] }
  have gn : G ≠ ⊥ := by
    intro h
    have hφ' : φ ∈ G := fun _ hy => hs hy
    rw [h,Submodule.mem_bot] at hφ'
    exact hφ (by rw [hφ'];rfl)
  let _ : Nontrivial G := Submodule.nontrivial_iff_ne_bot.mpr gn
  let T : End K G :=
    { toFun := fun g => ⟨g.val.comp A,fun p hp => g.property _ (fixed _ hp)⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  obtain ⟨r,hr⟩ := End.exists_eigenvalue (K := K) (V := ↥G) T
  obtain ⟨g,hg⟩ := hr.exists_hasEigenvector
  apply hg.2
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := reg.shifts r u
  have h : g.val (e x - A (d x)) = 0 := g.property _ (move x)
  have w : g.val (A (d x)) = r • g.val (d x) :=
    congrArg (fun q : G => q.val (d x)) hg.apply_eq_smul
  rw [map_sub,w] at h
  rwa [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul]

theorem chain_head (d e : RowMap K) (reg : rowRegular d e) :
    ∃ k : V K, k ≠ 0 ∧ d.ker = Submodule.span K {k} ∧
      ∃ L : P3 K →ₗ[K] V K, ∀ p, d (L p) = p := by
  have hr := LinearMap.range_eq_top.mpr reg.sur
  obtain ⟨L,hL⟩ := d.exists_rightInverse_of_surjective hr
  have h := d.finrank_range_add_finrank_ker
  rw [hr,finrank_top,show finrank K (P3 K) = 3 by simp [P3],
    show finrank K (V K) = 4 by simp [V]] at h
  have hk : d.ker ≠ ⊥ := fun eq => by rw [eq,finrank_bot] at h;omega
  obtain ⟨k,hm,hn⟩ := d.ker.ne_bot_iff.mp hk
  exact ⟨k,hn,(Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
    (by rw [finrank_span_singleton hn];omega)).symm,L,fun p => DFunLike.congr_fun hL p⟩

end
end Square39
