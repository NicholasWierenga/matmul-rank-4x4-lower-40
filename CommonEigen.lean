module

public import Resolvent

@[expose] public section

/-! A common eigenvector when the commutator has rank at most one. -/
namespace Rank38
open Module LinearMap
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem invariant_commuting [Infinite K] (A B : End K X)
    (v : X) (hv : v ≠ 0) (φ : X →ₗ[K] K) (comm : ∀ y, A (B y) - B (A y) = φ y • v) :
    ∃ W : Submodule K X, W ≠ ⊥ ∧ W ≤ W.comap A ∧ W ≤ W.comap B ∧ W ≤ φ.ker := by
  let R : Set X := {x | ∃ c d : K, ¬ A.HasEigenvalue c ∧ ¬ B.HasEigenvalue d ∧
    shifted B d (shifted A c x) = v}
  let W := Submodule.span K R
  have rev (x : X) (c d : K) (hc : ¬ A.HasEigenvalue c) (hd : ¬ B.HasEigenvalue d)
      (h : shifted B d (shifted A c x) = v) :
      φ x = 0 ∧ shifted A c (shifted B d x) = v := by
    apply reverse_solution _ _ (regular_inj A c hc) (regular_inj B d hd) v x φ _ h
    intro y
    change (A (B y - d • y) - c • (B y - d • y)) -
      (B (A y - c • y) - d • (A y - c • y)) = φ y • v
    rw [map_sub,map_sub,map_smul,map_smul,smul_sub,smul_sub,smul_comm c d,← comm y]
    abel
  refine ⟨W,?_,?_,?_,?_⟩
  · obtain ⟨c,hc⟩ := A.finite_hasEigenvalue.exists_notMem
    obtain ⟨d,hd⟩ := B.finite_hasEigenvalue.exists_notMem
    obtain ⟨y,hy⟩ := regular_preimage B d hd v
    obtain ⟨x,hx⟩ := regular_preimage A c hc y
    have he : shifted B d (shifted A c x) = v := by rw [hx,hy]
    exact W.ne_bot_iff.mpr ⟨x,Submodule.subset_span (show x ∈ R from ⟨c,d,hc,hd,he⟩),
      fun h => hv (by rw [← he,h,map_zero,map_zero])⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨c,d,hc,hd,h⟩
    have mem : x ∈ W := Submodule.subset_span (show x ∈ R from ⟨c,d,hc,hd,h⟩)
    have h1 : shifted A c x ∈ W := by
      apply resolvent_span A
      intro t ht y hy
      exact Submodule.subset_span (show y ∈ R from ⟨t,d,ht,hd,by rw [hy,h]⟩)
    exact (W.sub_mem_iff_left (W.smul_mem c mem)).mp h1
  · apply Submodule.span_le.mpr
    rintro x ⟨c,d,hc,hd,h⟩
    have mem : x ∈ W := Submodule.subset_span (show x ∈ R from ⟨c,d,hc,hd,h⟩)
    have h1 : shifted B d x ∈ W := by
      apply resolvent_span B
      intro t ht y hy
      have h2 := (rev x c d hc hd h).2
      obtain ⟨b,hb⟩ := regular_preimage B t ht v
      obtain ⟨z,hz⟩ := regular_preimage A c hc b
      have hz' : shifted B t (shifted A c z) = v := by rw [hz,hb]
      have he := (rev z c t hc ht hz').2
      have yz : y = z := regular_inj B t ht (hy.trans (regular_inj A c hc (h2.trans he.symm)))
      rw [yz]
      exact Submodule.subset_span (show z ∈ R from ⟨c,t,hc,ht,hz'⟩)
    exact (W.sub_mem_iff_left (W.smul_mem d mem)).mp h1
  · apply Submodule.span_le.mpr
    rintro x ⟨c,d,hc,hd,h⟩
    exact (rev x c d hc hd h).1

theorem eigen_commuting [IsAlgClosed K] [Nontrivial X] (A B : End K X)
    (h : ∀ x, A (B x) = B (A x)) : ∃ (x : X) (c d : K), x ≠ 0 ∧ A x = c • x ∧ B x = d • x := by
  obtain ⟨c,hc⟩ := A.exists_eigenvalue
  let W := A.eigenspace c
  have hB : ∀ x ∈ W, B x ∈ W := by
    intro x hx
    exact End.mem_eigenspace_iff.mpr (by rw [h,End.mem_eigenspace_iff.mp hx,map_smul])
  let C : End K W := B.restrict hB
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr (End.hasEigenvalue_iff.mp hc)
  obtain ⟨d,hd⟩ := C.exists_eigenvalue
  obtain ⟨x,hx⟩ := hd.exists_hasEigenvector
  exact ⟨x.val,c,d,fun h0 => hx.2 (Subtype.ext h0),End.mem_eigenspace_iff.mp x.property,
    congrArg Subtype.val hx.apply_eq_smul⟩

theorem eigen_rank_one [IsAlgClosed K] [Nontrivial X] (A B : End K X) (L : Submodule K X)
    (hL : finrank K L ≤ 1) (comm : ∀ x, A (B x) - B (A x) ∈ L) :
    ∃ (x : X) (c d : K), x ≠ 0 ∧ A x = c • x ∧ B x = d • x := by
  by_cases h : L = ⊥
  · rw [h] at comm
    exact eigen_commuting A B (fun x => sub_eq_zero.mp (comm x))
  obtain ⟨v,hv,hv0⟩ := L.ne_bot_iff.mp h
  have eq : Submodule.span K {v} = L :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      (by rw [finrank_span_singleton hv0]; exact hL)
  obtain ⟨ψ,hψ,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule K X) from hv0)
  let φ := (ψ v)⁻¹ • (ψ.comp (A.comp B - B.comp A))
  have he (x : X) : A (B x) - B (A x) = φ x • v := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ comm x : _ ∈ Submodule.span K {v})
    change A (B x) - B (A x) = ((ψ v)⁻¹ * ψ (A (B x) - B (A x))) • v
    rw [← hr,map_smul,smul_eq_mul,mul_comm r,inv_mul_cancel_left₀ hψ]
  obtain ⟨W,hw,ha,hb,hφ⟩ := invariant_commuting A B v hv0 φ he
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  let A' : End K W := A.restrict (p := W) (fun _ h => ha h)
  let B' : End K W := B.restrict (p := W) (fun _ h => hb h)
  have he' (x : W) : A' (B' x) = B' (A' x) := by
    apply Subtype.ext
    exact sub_eq_zero.mp ((he x.val).trans (by rw [LinearMap.mem_ker.mp (hφ x.property),zero_smul]))
  obtain ⟨x,c,d,hx,h1,h2⟩ := eigen_commuting A' B' he'
  exact ⟨x.val,c,d,fun k => hx (Subtype.ext k),congrArg Subtype.val h1,congrArg Subtype.val h2⟩

end
end Rank38
