module

public import TraceWitness344

@[expose] public section

/-! Observed commutativity lifts unless projected rank is at most
two on an entire plane of arguments. -/
namespace Rect33.Commuting
open Module
noncomputable section
variable {K W U Y : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable [AddCommGroup Y] [Module K Y]
variable [AddCommGroup U] [Module K U] [FiniteDimensional K U]

theorem flat [IsAlgClosed K] [CharZero K] (q : W →ₗ[K] Y)
    (A : U →ₗ[K] End K W) (ud : finrank K U = 3) (wd : finrank K W = 4)
    (small : finrank K q.ker ≤ 1)
    (e : U) (en : e ≠ 0) (ae : A e = 1) (x y : U)
    (sym : ∀ v, q (A x (A y v)) = q (A y (A x v)))
    (ne : A x * A y ≠ A y * A x) :
    ∃ H : Submodule K U, 2 ≤ finrank K H ∧ ∀ u ∈ H, finrank K (q.comp (A u)).range ≤ 2 := by
  obtain ⟨l,ln,cap,c,d,hc,hd⟩ := witness q wd small _ _ sym ne
  obtain ⟨b,hb⟩ := DFunLike.ne_iff.mp ln
  have bn : l b ≠ 0 := hb
  let p := l.comp (A.flip b)
  have pn : p ≠ 0 := by
    intro h
    apply bn
    have e₁ : p e = l b := by change l (A e b) = _;rw [ae,End.one_apply]
    rw [← e₁,h,LinearMap.zero_apply]
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero pn
  refine ⟨p.ker,by omega,?_⟩
  intro z h
  have sub : (A z).range ≤ l.ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    obtain ⟨r,s,t,rfl⟩ := spanning A ud e en ae x y ne z
    change l (A _ b) = 0 at h
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      ae,End.one_apply,hc,hd,smul_eq_mul] at h ⊢
    have z : r + s*c + t*d = 0 := by
      apply (mul_eq_zero.mp _).resolve_right bn
      rwa [add_mul,add_mul,mul_assoc,mul_assoc]
    rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul,z,zero_mul]
  have into : (q.comp (A z)).range ≤ (q.domRestrict l.ker).range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨_,sub ⟨v,rfl⟩⟩,rfl⟩
  exact (Submodule.finrank_mono into).trans cap

end
end Rect33.Commuting
#print axioms Rect33.Commuting.flat
