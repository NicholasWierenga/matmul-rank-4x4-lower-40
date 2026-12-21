module

public import MovingSlice

@[expose] public section

/-! Distinct three-dimensional value spaces force an eighth
dimension in the sum over a pencil of centers. -/
namespace Moving39
open Module MMRank Matrix Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K)

abbrev values (f : V K) := (fibre Q f).map (Q.flip v)
abbrev generated (S : Set (V K)) : Submodule K X := ⨆ f : S, fibre Q f.val

omit [FiniteDimensional K X] in
theorem fibre_in {S : Set (V K)} (f : V K) (hf : f ∈ S) :
    fibre Q f ≤ generated Q S := le_iSup (fun f : S => fibre Q f.val) ⟨f,hf⟩

omit [FiniteDimensional K X] in
theorem included_line (f g h : V K) (fn : f ⬝ᵥ v ≠ 0)
    (out : h ∉ Submodule.span K {g}) (le : fibre Q h ≤ fibre Q f ⊔ fibre Q g) :
    values Q v h ≤ values Q v f := by
  obtain ⟨u,hn,zero⟩ := separate_row _ h out
  have gu : g ⬝ᵥ u = 0 := zero _ (Submodule.subset_span (Set.mem_singleton _))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,z,hz,id⟩ := Submodule.mem_sup.mp (le hx)
  change Q x v ∈ values Q v f
  rw [fibre_value Q h x hx u hn v,← id,map_add,LinearMap.add_apply,
    show Q z u = 0 from hz _ gu,add_zero,fibre_value Q f y hy v fn u]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨_,hy,rfl⟩)

variable {Q v} {S : Set (V K)}
namespace SliceData
variable (A : SliceData Q v S)
include A

theorem values_dim (f : V K) (hf : f ∈ S) : finrank K (values Q v f) = 3 := by
  have h := fibre_size Q f v (A.good _ hf)
  rw [A.dim _ hf,A.core] at h
  unfold values
  omega

theorem different (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (ne : values Q v f ≠ values Q v g) : g ∉ Submodule.span K {f} := by
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  apply ne
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [A.values_dim _ hf,A.values_dim _ hg])
  apply Submodule.map_mono
  intro x hx u hu
  have cn : c ≠ 0 := fun h => (A.good _ hg) (by rw [h,zero_smul,zero_dotProduct])
  rw [smul_dotProduct,smul_eq_mul] at hu
  exact hx _ ((mul_eq_zero.mp hu).resolve_left cn)

theorem pair_extra [Infinite K] (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (ne : values Q v f ≠ values Q v g) (u : V K) (fu : f ⬝ᵥ u = 0) (gu : g ⬝ᵥ u = 0) :
    8 ≤ finrank K ↥(generated Q S ⊓ (Q.flip u).ker : Submodule K X) := by
  let H := generated Q S ⊓ (Q.flip u).ker
  let W := fibre Q f ⊔ fibre Q g
  have gn := A.different _ hf _ hg ne
  have fn := A.different _ hg _ hf ne.symm
  have d := pair_size Q S 4 A.dim f hf g hg gn
  rw [A.core] at d
  have cover : W ≤ H := le_inf (sup_le (fibre_in _ f hf) (fibre_in _ g hg))
    (pair_in Q f g u fu gu)
  obtain ⟨c,hc⟩ := ((A.open' _ hf _ hg).insert 0).exists_notMem
  let h := f+c • g
  have cn : c ≠ 0 := fun e => hc (Or.inl e)
  have hs : h ∈ S := by_contra (fun e => hc (Or.inr e))
  have hu : h ⬝ᵥ u = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,fu,gu,smul_zero,add_zero]
  have ha : fibre Q h ≤ H := le_inf (fibre_in _ _ hs) (fun _ hx => hx u hu)
  have ng : h ∉ Submodule.span K {g} := fun e => fn
    ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton g)))).mp e)
  have nf : h ∉ Submodule.span K {f} := fun e => gn
    ((Submodule.smul_mem_iff _ cn).mp ((Submodule.add_mem_iff_right _
      (Submodule.subset_span (Set.mem_singleton f))).mp e))
  have lt : W < H := by
    apply lt_of_le_not_ge cover
    intro back
    have h1 := included_line Q v f g h (A.good _ hf) ng (ha.trans back)
    have h2 := included_line Q v g f h (A.good _ hg) nf
      ((ha.trans back).trans (sup_comm _ _).le)
    exact ne ((Submodule.eq_of_le_of_finrank_le h1
      (by rw [A.values_dim _ hf,A.values_dim _ hs])).symm.trans
      (Submodule.eq_of_le_of_finrank_le h2 (by rw [A.values_dim _ hg,A.values_dim _ hs])))
  have hh := Submodule.finrank_lt_finrank_of_lt lt
  change finrank K W + 1 = 4+4 at d
  change 8 ≤ finrank K H
  omega

end SliceData
end
end Moving39
