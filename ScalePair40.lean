module

public import LivePair40

@[expose] public section

/-! The determinant quotient scales inversely in the word and
is unchanged by rescaling the second column. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

def turn (c e : K) : Module.End K (Slots K) :=
  repeatMap ((e • (LinearMap.id : Module.End K (V K))).prodMap
    ((e*c) • (LinearMap.id : Module.End K (V K))))

theorem turn_source (a : Square K I) (η θ : V K) (x : Slots K) (j : Fin 5)
    (c e : K) :
    pairSource a η θ (turn c e x j) =
      e • pairSource a η (c • θ) (x j) := by
  change words a η (e • (x j).1) + words a θ ((e*c) • (x j).2) =
    e • (words a η (x j).1 + words a (c • θ) (x j).2)
  have hw : words a (c • θ) (x j).2 = c • words a θ (x j).2 := by
    funext i
    rw [Pi.smul_apply,words_apply,words_apply,pts,pts,mulVec_smul,dotProduct_smul]
  rw [hw,map_smul,map_smul,smul_add,mul_smul]

theorem target_scale (a : Square K I) (η θ : V K) (c : K) (w : Base a η) :
    target a η (c • θ) w = c • target a η θ w := by
  funext j
  change (a.toCoefficients.beta.leftInverse (w j).val) *ᵥ (c • θ) =
    c • ((a.toCoefficients.beta.leftInverse (w j).val) *ᵥ θ)
  rw [mulVec_smul]

theorem turn_det (c e : K) (cn : c ≠ 0) :
    ((turn c e).prodMap (c⁻¹ • (LinearMap.id : Module.End K (Values K)))).det = e^40 := by
  rw [LinearMap.det_prodMap,turn,repeatMap,LinearMap.det_pi
    (fun _ : Fin 5 => (e • (LinearMap.id : Module.End K (V K))).prodMap
      ((e*c) • (LinearMap.id : Module.End K (V K))))]
  have dv : finrank K (V K) = 4 := by simp [V]
  have dv5 : finrank K (Values K) = 20 := by simp [Values,Many,V,Module.finrank_pi_fintype]
  simp only [LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,dv,dv5,
    mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show (e^4*(e*c)^4)^5 = e^40 * c^20 by ring]
  rw [mul_assoc,← mul_pow,mul_inv_cancel₀ cn,one_pow,mul_one]

namespace Point
variable (p : Point a η) (E : Model a η)
variable {c e : K} (cn : c ≠ 0) (en : e ≠ 0)

def scale : Point a η where
  θ := c • p.θ
  y := e • p.y
  out := fun h => p.out ((Submodule.smul_mem_iff _ cn).mp h)
  live := fun i => mul_ne_zero en (p.live i)
  base := Submodule.smul_mem _ _ p.base
  T := p.T.comp (turn c e)
  R := p.R.comp (c⁻¹ • (LinearMap.id : Module.End K (Values K)))
  zero := by
    intro x
    rw [target_scale,LinearMap.comp_apply,p.zero,smul_zero]
  right := by
    intro z
    rw [target_scale,LinearMap.comp_apply,p.right,LinearMap.smul_apply,LinearMap.id_apply,
      smul_inv_smul₀ cn]
  label := by
    intro x j
    rw [LinearMap.comp_apply,p.label,turn_source,smul_mul_assoc,mul_smul_comm]

theorem jac_scale : (p.scale cn en).jac E = p.jac E * e^40 := by
  let U := (turn c e).prodMap (c⁻¹ • (LinearMap.id : Module.End K (Values K)))
  have eq : E.symm.toLinearMap.comp ((p.scale cn en).T.coprod (p.scale cn en).R) =
      (E.symm.toLinearMap.comp (p.T.coprod p.R)).comp U := by rfl
  rw [jac,eq,LinearMap.det_comp,show U.det = e^40 from turn_det c e cn]
  rfl

theorem ratio_scale (size : Fintype.card I = 39) (j : I) :
    (p.scale cn en).y j * (p.scale cn en).ratio E = p.y j * p.ratio E := by
  rw [ratio,ratio,jac_scale]
  change e * p.y j * ((∏ i, e * p.y i) / _) = _
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,size,← mul_div_assoc,
    show e * p.y j * (e^39 * (∏ i, p.y i)) = p.y j * (∏ i, p.y i) * e^40 by ring,
    mul_div_mul_right _ _ (pow_ne_zero _ en),mul_div_assoc]

end Point

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Point.ratio_scale
