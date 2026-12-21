module

public import OrbitDirect344

@[expose] public section

/-! Split residuals force a conic. When the predecessor has
dimension three, every residual splits. -/
namespace Rect33.Orbit
open Module
noncomputable section
variable {K W F : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]

variable {X : End K W} {b : W} {J : Submodule K (F →ₗ[K] W)}
variable [IsAlgClosed K] (m : Missing X b J)
include m

omit [FiniteDimensional K F] in
theorem cross_zero (g : F →ₗ[K] W) (hg : g ∈ pred X J) (hg' : shift X g ∈ pred X J) :
    g = 0 := by
  have s : Stable X ⊥ := by intro x hx;rw [Submodule.mem_bot] at hx;rw [hx,map_zero];exact Submodule.zero_mem _
  apply pair_top m s (by rw [finrank_bot];omega) (Submodule.neg_mem _ hg') hg
  rw [neg_add_cancel,LinearMap.range_zero]

omit [FiniteDimensional K F] in
theorem split_conic (g : F →ₗ[K] W) (gn : g ≠ 0) (a b' : K)
    (left : ∃ u ∈ pred X J, ∃ v ∈ pred X J, shift X g - a • g = u + shift X v)
    (right : ∃ p ∈ pred X J, ∃ q ∈ pred X J,
      shift X (shift X g) - b' • g = p + shift X q) : b' = a^2 := by
  obtain ⟨u,hu,v,hv,L⟩ := left
  obtain ⟨p,hp,q,hq,R⟩ := right
  let D := pred X J
  have first : a • p - b' • u ∈ D := D.sub_mem (D.smul_mem a hp) (D.smul_mem b' hu)
  have second : a • q - p - b' • v ∈ D :=
    D.sub_mem (D.sub_mem (D.smul_mem a hq) hp) (D.smul_mem b' hv)
  have eq : shift X (shift X (u + shift X v)) - b' • (u + shift X v)
      - (shift X (p + shift X q) - a • (p + shift X q)) = 0 := by
    rw [← L,← R]
    simp only [map_sub,map_smul]
    module
  have vz : v = 0 := by
    apply four_top m first second (D.sub_mem hu hq) hv
    refine Eq.trans ?_ eq
    simp only [map_add,map_sub,map_smul]
    module
  rw [vz,map_zero,add_zero] at L
  by_contra ne
  have mem : (b' - a^2) • g ∈ J := by
    have t : shift X u + a • u - (p + shift X q) ∈ J :=
      J.sub_mem (J.add_mem hu.2 (J.smul_mem a hu.1)) (J.add_mem hp.1 hq.2)
    rw [← L,← R] at t
    refine Eq.mp (congrArg (fun w => w ∈ J) ?_) t
    simp only [map_sub,map_smul]
    module
  have gm : g ∈ J := (J.smul_mem_iff (sub_ne_zero.mpr ne)).mp mem
  have km : shift X g ∈ J := (J.sub_mem_iff_left (J.smul_mem a gm)).mp (L.symm ▸ hu.1)
  have tm : shift X (shift X g) ∈ J :=
    (J.sub_mem_iff_left (J.smul_mem b' gm)).mp (R.symm ▸ J.add_mem hp.1 hq.2)
  exact gn (cross_zero m g ⟨gm,km⟩ ⟨km,tm⟩)

theorem all_split (dim : finrank K J ≤ 6) (large : finrank K (pred X J) = 3) :
    ∀ g ∈ J, ∃ u ∈ pred X J, ∃ v ∈ pred X J, g = u + shift X v := by
  let P := pred X J
  let T : (P × P) →ₗ[K] (F →ₗ[K] W) :=
    (P.subtype.coprod ((shift X).comp P.subtype))
  have sub : T.range ≤ J := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact J.add_mem u.property.1 v.property.2
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ h
    change u.val + shift X v.val = 0 at h
    have sg : shift X v.val ∈ P := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact P.neg_mem u.property
    have vz := cross_zero m _ v.property sg
    rw [vz,map_zero,add_zero] at h
    exact Prod.ext (Subtype.ext h) (Subtype.ext vz)
  have full := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,show finrank K P = 3 from large]
    exact dim)
  intro g hg
  obtain ⟨⟨u,v⟩,e⟩ := full.ge hg
  exact ⟨u.val,u.property,v.val,v.property,e.symm⟩

end
end Rect33.Orbit
#print axioms Rect33.Orbit.split_conic
#print axioms Rect33.Orbit.all_split
