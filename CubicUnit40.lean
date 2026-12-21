module

public import CubicRepeated40

@[expose] public section

/-! Dividing by the unit modulo the quintic gives a perfect
pairing on the two four-spaces. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}

namespace Model5
variable [IsAlgClosed K] (A : Model5 a η S g q)
include A


theorem coprime : IsCoprime q g := by
  apply isCoprime_of_dvd _ _ (fun h => A.nonzero h.1)
  intro z bad _ dq dg
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root z
    (fun e => bad (isUnit_iff_degree_eq_zero.mpr e))
  exact A.no_shared_root s (hs.dvd dg) (hs.dvd dq)

omit A [IsAlgClosed K] [Fintype I] in
theorem mod_equal (hg : g.Monic) {p r : K[X]} (dv : g ∣ p - r) : p %ₘ g = r %ₘ g := by
  have z : modByMonicHom g (p-r) = 0 := (modByMonic_eq_zero_iff_dvd hg).mpr dv
  rw [map_sub] at z
  exact sub_eq_zero.mp z

theorem functional : ∃ ℓ : Dual K K[X],
    (∀ w, g ∣ w → ℓ w = 0) ∧
    (∀ w ∈ H K 4, ℓ (w*q) = w.coeff 4) := by
  obtain ⟨r,s,e⟩ := A.coprime
  let ℓ := (lcoeff K 4).comp ((modByMonicHom g).comp (times r))
  refine ⟨ℓ,?_,?_⟩
  · intro w hw
    change (r*w %ₘ g).coeff 4 = 0
    rw [(modByMonic_eq_zero_iff_dvd A.mon).mpr (dvd_mul_of_dvd_right hw r),coeff_zero]
  intro w hw
  have dv : g ∣ r*(w*q)-w := by
    refine ⟨-s*w,?_⟩
    linear_combination w*e
  change (r*(w*q) %ₘ g).coeff 4 = _
  rw [mod_equal A.mon dv,A.short hw]

def quotient : K[X] →ₗ[K] V K := A.model.L.comp (modByMonicHom g)

theorem quotient_onto : A.quotient.range = ⊤ := by
  apply top_unique
  intro y hy
  obtain ⟨w,hw,rfl⟩ := A.all.ge hy
  exact ⟨w,congrArg A.model.L (A.short hw)⟩

theorem pairing_zero {ℓ : Dual K K[X]} (kill : ∀ w, g ∣ w → ℓ w = 0)
    (read : ∀ w ∈ H K 4, ℓ (w*q) = w.coeff 4)
    {u : K[X]} (hu : u ∈ H K 3) {p : K[X]} (hp : A.quotient p = 0) :
    ℓ (u*p) = 0 := by
  obtain ⟨c,hc⟩ := A.scalar (A.reduced p) hp
  have off : ℓ (u*(g*(p /ₘ g))) = 0 := kill _ ⟨_,mul_left_comm _ _ _⟩
  have low : ℓ (u*q) = 0 := (read u (mono (by decide : 3 ≤ 4) hu)).trans
    (coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hom.mp hu)))
  have e := congrArg (fun w => ℓ (u*w)) (modByMonic_add_div p g)
  change ℓ (u*(p %ₘ g+g*(p /ₘ g))) = ℓ (u*p) at e
  rw [mul_add,map_add,off,hc,mul_smul_comm,map_smul,low,smul_zero,add_zero] at e
  exact e.symm

omit A [IsAlgClosed K] [Fintype I] in
theorem nondegenerate {ℓ : Dual K K[X]}
    (read : ∀ w ∈ H K 4, ℓ (w*q) = w.coeff 4)
    {u : K[X]} (hu : u ∈ H K 3) (off : ∀ w, ℓ (u*w) = 0) : u = 0 := by
  by_contra nz
  let n := 4-u.natDegree
  have h : u.natDegree+n=4 := by unfold n;have := hom.mp hu;omega
  have small : u*X^n ∈ H K 4 := hom.mpr
    (by rw [natDegree_mul nz (pow_ne_zero _ X_ne_zero),natDegree_X_pow,h])
  have z : (u*X^n).coeff 4 = 0 := (read _ small).symm.trans
    (by rw [mul_assoc];exact off _)
  rw [← h,coeff_mul_X_pow,coeff_natDegree] at z
  exact leadingCoeff_ne_zero.mpr nz z

theorem pair :
    ∃ (T : V K ≃ₗ[K] V K) (ℓ : Dual K K[X]),
      (∀ w, g ∣ w → ℓ w = 0) ∧
      ∀ u v h, T u ⬝ᵥ (v ᵥ* (A.model.C h).val) =
        ℓ (A.cubics u * (A.cubics v * h.val)) := by
  obtain ⟨ℓ,kill,read⟩ := A.functional
  obtain ⟨R,hR⟩ := A.quotient.exists_rightInverse_of_surjective A.quotient_onto
  let M : K[X] →ₗ[K] Dual K K[X] := (ℓ.compRight K).comp (LinearMap.mul K K[X])
  let L := (M.flip.comp R).flip
  let T := (dotProductEquiv K (Fin 4)).symm.toLinearMap.comp (L.comp A.cubics)
  have hit (u : V K) (w : K[X]) : T u ⬝ᵥ A.quotient w = ℓ (A.cubics u*w) := by
    have z := A.pairing_zero kill read ((A.model.P u).property)
      (show A.quotient (R (A.quotient w) - w) = 0 by
        rw [map_sub,show A.quotient (R (A.quotient w)) = A.quotient w from
          DFunLike.congr_fun hR _,sub_self])
    rw [mul_sub,map_sub] at z
    refine Eq.trans ?_ (sub_eq_zero.mp z)
    exact DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply (L (A.cubics u))) _
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    have e : A.cubics u = 0 := nondegenerate read ((A.model.P u).property) (fun w => by
      rw [← hit,h,zero_dotProduct])
    exact A.model.P.injective (Subtype.ext (e.trans (congrArg Subtype.val (A.model.P.map_zero)).symm))
  refine ⟨LinearEquiv.ofInjectiveEndo T inj,ℓ,kill,?_⟩
  intro u v w
  rw [A.model.read]
  exact (congrArg (fun y => T u ⬝ᵥ y)
    (A.remainder (Forms.mul (n:=3) (m:=4) (A.model.P v).property w.property)).symm).trans (hit _ _)


end Model5

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Model5.pair
