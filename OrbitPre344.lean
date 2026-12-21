module

public import OrbitStep344

@[expose] public section

/-! The predecessor of a space avoiding invariant planes has
injective restriction to every eigenfunctional of a cyclic operator. -/
namespace Rect33.Orbit
open Module
noncomputable section
variable {K W F : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup F] [Module K F] [FiniteDimensional K F]

abbrev shift (X : End K W) : End K (F →ₗ[K] W) := X.compRight K

abbrev pred (X : End K W) (J : Submodule K (F →ₗ[K] W)) := J ⊓ J.comap (shift X)

structure Missing (X : End K W) (b : W) (J : Submodule K (F →ₗ[K] W)) : Prop
    extends Cyclic X b where
  avoid : ∀ L : Submodule K W, Stable X L → finrank K L = 2 →
    ∀ g ∈ J, g.range ≤ L → g = 0

variable {X : End K W} {b : W} {J : Submodule K (F →ₗ[K] W)}
variable [IsAlgClosed K] (m : Missing X b J)
include m

omit [FiniteDimensional K F] in
theorem narrow (L : Submodule K W) (s : Stable X L) (d : finrank K L ≤ 2)
    (g : F →ₗ[K] W) (hg : g ∈ J) (into : g.range ≤ L) : g = 0 := by
  by_cases zero : finrank K L = 0
  · exact LinearMap.range_eq_bot.mp
      (le_bot_iff.mp (into.trans (Submodule.finrank_eq_zero.mp zero).le))
  by_cases two : finrank K L = 2
  · exact m.avoid L s two g hg into
  have small : L ≠ ⊤ := by intro e;rw [e,finrank_top,m.dim] at d;omega
  obtain ⟨P,hp,sp,dp⟩ := invariant_grow L s small
  exact m.avoid P sp (by omega) g hg (into.trans hp)

omit [FiniteDimensional K F] in
theorem no_eigen (g : F →ₗ[K] W) (hg : g ∈ J) (c : K) (eq : shift X g = c • g) :
    g = 0 := by
  apply narrow m (minus X c).ker _ ((ray_dim m.toCyclic c).trans (by decide)) g hg
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,subtract,sub_eq_zero]
    exact DFunLike.congr_fun eq x
  intro x hx
  rw [LinearMap.mem_ker,← switch,LinearMap.mem_ker.mp hx,map_zero]

omit [FiniteDimensional K F] in
theorem pre_clear (L : Submodule K W) (s : Stable X L) (d : finrank K L ≤ 3)
    (g : F →ₗ[K] W) (hg : g ∈ pred X J) (into : g.range ≤ L) : g = 0 := by
  by_cases low : finrank K L ≤ 2
  · exact narrow m L s low g hg.1 into
  let _ : Nontrivial L := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K L)
  let T : End K L := X.restrict s
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (K:=K) (V:=L) T
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  let A := (minus X c).domRestrict L
  have stable : Stable X A.range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨X v.val,s _ v.property⟩,(switch c v.val).symm⟩
  have size : finrank K A.range ≤ 2 := by
    have nbot : A.ker ≠ ⊥ := by
      apply A.ker.ne_bot_iff.mpr
      refine ⟨x,?_,hx.2⟩
      change X x.val - c • x.val = 0
      exact sub_eq_zero.mpr (congrArg Subtype.val hx.apply_eq_smul)
    have hi := A.finrank_range_add_finrank_ker
    have lo := Submodule.one_le_finrank_iff.mpr nbot
    omega
  apply no_eigen m g hg.1 c
  apply sub_eq_zero.mp
  apply narrow m _ stable size _ (J.sub_mem hg.2 (J.smul_mem c hg.1))
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨g v,into ⟨v,rfl⟩⟩,rfl⟩

theorem pre_bound : finrank K (pred X J) ≤ finrank K F := by
  obtain ⟨c,_,dim⟩ := cover m.toCyclic ⊥
    (by intro x hx;rw [Submodule.mem_bot] at hx;rw [hx,map_zero];exact Submodule.zero_mem _)
    (by rw [finrank_bot];omega)
  let L := (minus X c).range
  let P := pred X J
  let T : P →ₗ[K] F →ₗ[K] (W ⧸ L) := (L.mkQ.compRight K).domRestrict P
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro g hg
    apply Subtype.ext
    apply pre_clear m L (ray_stable c) dim.le _ g.property
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun hg x)
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_linearMap,Submodule.finrank_quotient,m.dim,
    show finrank K L = 3 from dim,show 4-3 = 1 from rfl,mul_one] at hi

end
end Rect33.Orbit
#print axioms Rect33.Orbit.pre_bound
