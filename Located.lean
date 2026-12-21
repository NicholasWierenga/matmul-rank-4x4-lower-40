module

public import UseCorner
public import PairUpper
public import SmallOperator

@[expose] public section

/-! Physical rows, the associated test operators, and a fixed
normalization can all be chosen on each good hyperplane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

variable {S : Set (V K)} {f : V K}

structure Located (a : Square K I) (η f : V K) where
  h : I → Kˣ
  J : Chart K
  R : Test K
  rd : Ready (a.rescale h) η J R f
  safe : safeAmple (pts (a.rescale h) η) J
  u : P3 K
  c : Corner (a.rescale h) η J u
  unit : ∀ i, words a η (u ᵥ* J) i ≠ 0

theorem locate [IsAlgClosed K] (G : Window a η S 5) (hr : Fintype.card I = 38)
    (mx : Maximal a η) (hf : f ∈ S) : Nonempty (Located a η f) := by
  obtain ⟨fn,h,J,R,_,rd,safe⟩ := G.center _ hf
  have hz := (projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim _ hf)
  obtain ⟨v,c,unit⟩ := corner_exists _ _ _ _ _ rd hr (max_rescale a η mx h) safe hz
  refine ⟨⟨h,J,R,rd,safe,v,c,?_⟩⟩
  intro i hi
  apply unit i
  change (a.toCoefficients.rescale h).alpha (vecMulVec η (v ᵥ* J)) i = 0
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
  change ((h i)⁻¹ : Kˣ).val * words a η (v ᵥ* J) i = 0
  rw [hi,mul_zero]

namespace Located
variable (D : Located a η f)

abbrev row := D.u ᵥ* D.J
theorem proper (v : P3 K) (hv : v ≠ 0) : v ᵥ* D.J ≠ 0 :=
  fun e => hv (rows_inj _ _ D.rd.core.hR (e.trans (map_zero D.J.vecMulLinear).symm))

theorem orth (v : P3 K) : f ⬝ᵥ (v ᵥ* D.J) = 0 := by
  rw [dotProduct_comm,← dotProduct_mulVec,D.rd.hf,dotProduct_zero]

theorem rn : D.row ≠ 0 := D.proper _ D.c.un

theorem small_pair [IsAlgClosed K] (prep : Prepared a η) :
    ∃ s, s ≠ 0 ∧ f ⬝ᵥ s = 0 ∧ finrank K (pairZ a η D.row s) ≤ 6 := by
  obtain ⟨v,iv,hv⟩ := D.c.small
  have vn : v ≠ 0 := fun e => iv.out (e.symm ▸ Submodule.zero_mem _)
  have sn := D.proper _ vn
  have cap := pair_upper prep sn D.unit (action_on_pair D.c iv)
  rw [hv] at cap
  exact ⟨_,sn,D.orth v,cap⟩

end Located
end
end Five39
