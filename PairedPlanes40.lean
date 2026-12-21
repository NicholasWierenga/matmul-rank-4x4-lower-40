module

public import PlanesLift40

@[expose] public section

/-! Two distinct defects give nine independent words, with two scalar parameters decoding all of their products modulo the base. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

structure Coupled (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    (D : Submodule K (Maps K)) (f g r s : V K) where
  sys : FixedJump a η S v D
  hf : f ∈ S
  hg : g ∈ S
  diff : valueAt a η v f ≠ valueAt a η v g
  left : Planar a η f r
  right : Planar a η g s
  apart : right.q ∉ Submodule.span K {left.q}

theorem FixedJump.couple [IsAlgClosed K] (A : FixedJump a η S v D) :
    ∃ f g r s : V K, Nonempty (Coupled a η S v D f g r s) := by
  obtain ⟨f,hf,g,hg,diff⟩ := A.two_values
  obtain ⟨r,L,l⟩ := A.plane_lift hf
  obtain ⟨s,R,x⟩ := A.plane_lift hg
  refine ⟨f,g,r,s,⟨⟨A,hf,hg,diff,L,R,?_⟩⟩⟩
  intro h
  have m : R.q ∈ valueAt a η v f := (Submodule.span_singleton_le_iff_mem _ _).mpr l h
  have eq (p : V K) (hp : p ∈ S) (h : R.q ∈ valueAt a η v p) :
      Submodule.span K {R.q} = valueAt a η v p :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      ((A.jump.band.values_dim _ hp).le.trans_eq (finrank_span_singleton R.qn).symm)
  exact diff ((eq f hf m).symm.trans (eq g hg x))

namespace Coupled

variable (P : Coupled a η S v D f g r s)

abbrev Param (a : Square K I) (η r s : V K) :=
  fullZ a η × coordinateHyperplane r × coordinateHyperplane s

def join : Param a η r s →ₗ[K] (I → K) :=
  (fullZ a η).subtype.coprod ((P.left.σ.domRestrict (coordinateHyperplane r)).coprod
    (P.right.σ.domRestrict (coordinateHyperplane s)))

def pairCode : K × K →ₗ[K] QuotB a η :=
  ((LinearMap.id : K →ₗ[K] K).smulRight P.left.q).coprod
    ((LinearMap.id : K →ₗ[K] K).smulRight P.right.q)

theorem pair_inj : Function.Injective P.pairCode := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨b,c⟩ h
  change b • P.left.q + c • P.right.q = 0 at h
  have z : c = 0 := by
    by_contra nz
    apply P.apart
    apply (Submodule.smul_mem_iff _ nz).mp
    rw [eq_neg_of_add_eq_zero_right h]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  rw [z,zero_smul,add_zero] at h
  exact Prod.ext ((smul_eq_zero.mp h).resolve_right P.left.qn) z

theorem law (w : Param a η r s) (u : V K) :
    (B0 a η).mkQ (words a η u * P.join w) =
      P.pairCode (w.2.1.val ⬝ᵥ u,w.2.2.val ⬝ᵥ u) := by
  have eq := LinearMap.mem_ker.mp ((global_ker P.sys.jump.window.prep.hη).ge w.1.property)
  change globalDefect a η (w.1.val + (P.left.σ w.2.1.val + P.right.σ w.2.2.val)) u = _
  rw [map_add,map_add,eq,zero_add,P.left.law _ w.2.1.property,P.right.law _ w.2.2.property]
  rfl

theorem injective : Function.Injective P.join := by
  apply (injective_iff_map_eq_zero P.join).mpr
  rintro ⟨z,p,q⟩ h
  have both (u : V K) : (p.val ⬝ᵥ u,q.val ⬝ᵥ u) = (0:K × K) := by
    apply P.pair_inj
    rw [← show (B0 a η).mkQ (words a η u * P.join (z,p,q)) =
          P.pairCode (p.val ⬝ᵥ u,q.val ⬝ᵥ u) from P.law _ _,h,mul_zero,map_zero,map_zero]
  have pn : p = 0 := by
    by_contra n
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ (show p.val ≠ 0 from fun e => n (Subtype.ext e))
    exact zero_ne_one ((congrArg Prod.fst (both u)).symm.trans ((dotProduct_comm _ _).trans hu))
  have qn : q = 0 := by
    by_contra n
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ (show q.val ≠ 0 from fun e => n (Subtype.ext e))
    exact zero_ne_one ((congrArg Prod.snd (both u)).symm.trans ((dotProduct_comm _ _).trans hu))
  subst p q
  change z.val + (P.left.σ 0 + P.right.σ 0) = 0 at h
  rw [map_zero,map_zero,zero_add,add_zero] at h
  exact Prod.ext (Subtype.ext h) rfl

theorem nine : finrank K P.join.range = 9 := by
  rw [LinearMap.finrank_range_of_inj P.injective]
  unfold Param
  rw [Module.finrank_prod,Module.finrank_prod,
    show finrank K (fullZ a η) = 3 from Nat.add_right_cancel P.sys.jump.core,
    show finrank K (coordinateHyperplane r) = 3 from Nat.add_right_cancel (hyper_dim _ P.left.rn),
    show finrank K (coordinateHyperplane s) = 3 from Nat.add_right_cancel (hyper_dim _ P.right.rn)]

theorem space_size : finrank K P.pairCode.range = 2 := by
  rw [LinearMap.finrank_range_of_inj P.pair_inj,Module.finrank_prod,finrank_self]

end Coupled

end
end Length39.Four
