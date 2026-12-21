module

public import InverseSize40

@[expose] public section

/-! At a center maximizing the rank of the inverse-space equations, no injective inverse relation lands in the center hyperplane. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

def probe (T : H →ₗ[K] End K (V K)) :
    V K →ₗ[K] inverseSpace T →ₗ[K] Dual K H where
  toFun f := ((dotProductBilin K K f).compRight K).domRestrict (inverseSpace T)
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro F
    apply LinearMap.ext
    intro h
    exact add_dotProduct f g (F.val h)
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro F
    apply LinearMap.ext
    intro h
    exact smul_dotProduct c f (F.val h)

def Highest (T : H →ₗ[K] End K (V K)) (f : V K) : Prop :=
  ∀ q, finrank K (probe T q).range ≤ finrank K (probe T f).range

theorem peak_live (T : H →ₗ[K] End K (V K)) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧ ∀ f ∈ S, Highest T f := by
  classical
  let _ : AddCommGroup (inverseSpace T) := Submodule.addCommGroup (R:=K) _
  have ex : ∃ m, ∃ q, finrank K (probe T q).ker = m := ⟨_,0,rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec ex
  refine ⟨_,kernel_open (probe T) (Nat.find ex),⟨q,hq.le⟩,?_⟩
  intro f hf u
  change finrank K (probe T f).ker ≤ Nat.find ex at hf
  have h := hf.trans (Nat.find_min' ex ⟨u,rfl⟩)
  have := (probe T u).finrank_range_add_finrank_ker
  have := (probe T f).finrank_range_add_finrank_ker
  omega

theorem Physical.no_inverse [CharZero K] [IsAlgClosed K] (P : Physical T)
    {f : V K} (high : Highest T f) (F : H →ₗ[K] V K) (hf : F ∈ inverseSpace T)
    (inj : Function.Injective F) (into : ∀ h, f ⬝ᵥ F h = 0) : False := by
  let D := inverseSpace T
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) _
  let x : D := ⟨F,hf⟩
  have zero : probe T f x = 0 := LinearMap.ext into
  have top : (probe T f).range = ⊤ := by
    apply top_unique
    intro l _
    obtain ⟨q,hq⟩ := (dotProductEquiv K (Fin 4)).surjective (l.comp F.leftInverse)
    have h : l = probe T q x := by
      apply LinearMap.ext
      intro v
      change l v = (dotProductEquiv K (Fin 4) q) (F v)
      rw [hq,LinearMap.comp_apply,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
    rw [h]
    apply tangent (probe T f) (probe T q) _ _ zero
    intro t
    have hq := high (q - t • f)
    rw [map_sub,map_smul] at hq
    exact hq
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos ((by decide : 0<3).trans_le P.dim.ge)
  obtain ⟨v,vn⟩ := exists_ne (0 : H)
  have xn : x ≠ 0 := fun h => vn (inj ((DFunLike.congr_fun (congrArg Subtype.val h) v).trans
    (map_zero _).symm))
  have hi := Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
    (show ∃ u ∈ (probe T f).ker, u ≠ 0 from ⟨x,zero,xn⟩))
  have eq := (probe T f).finrank_range_add_finrank_ker
  rw [top,finrank_top,Subspace.dual_finrank_eq,P.dim] at eq
  exact (show ∀ i j : ℕ, 1 ≤ i → 3+i=j → j≤3 → False by omega) _ _ hi eq P.inverse_size

end
end Length39.Four.Relations
