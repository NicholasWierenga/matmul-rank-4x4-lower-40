module

public import PassDet40
public import LivePair40

@[expose] public section

/-! Specialization of the two determinant factors. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

open Length39.Charts

variable {X : Type*} {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
variable {u : X → V K} {z : X → I → K}

theorem target_spec (a : Square K I) (η : V K)
    (hu : Spec φ u θ) (w : Base a η) :
    Spec φ (fun x => target a η (u x) w) (target a η θ w) := by
  apply Spec.coordinate
  intro j
  exact hu.map (a.toCoefficients.beta.leftInverse (w j).val).mulVecLin

omit [Fintype I] in
theorem weight_spec (hz : Spec φ z y) (w : Ambient K I) :
    Spec φ (fun x => weight (z x) w) (weight y w) :=
  (hz.map (LinearMap.mulLeft K w.1)).pair (Spec.const _ w.2)

theorem source_spec (a : Square K I) (η : V K) (hu : Spec φ u θ) (w : Trial K) :
    Spec φ (fun x => pairSource a η (u x) w) (pairSource a η θ w) := by
  simp only [source_formula]
  exact ((Spec.const _ (vecMulVec η w.1)).add (hu.map ((vecMulVecBilin K K).flip w.2))).map
    a.toCoefficients.alpha

theorem pack_spec (a : Square K I) (η : V K) (b : Many (Word K I))
    (hu : Spec φ u θ) (hz : Spec φ z y) (w : Slots K) :
    Spec φ (fun x => pack a η (u x) b (z x) w) (pack a η θ b y w) := by
  have hit : Spec φ (fun x => input a η (u x) w) (input a η θ w) :=
    Spec.coordinate (fun j => source_spec a η hu (w j))
  have other : Spec φ (fun x => repeatMap (LinearMap.mulRight K (z x)) (input a η (u x) w))
      (repeatMap (LinearMap.mulRight K y) (input a η θ w)) := by
    apply Spec.coordinate
    intro j
    exact (source_spec a η hu (w j)).bilin hz (LinearMap.mul K _)
  exact (hit.map (blend b)).pair other

theorem top_spec (a : Square K I) (η : V K) (b : Many (Word K I))
    (j : Slots K →ₗ[K] Ambient K I) (q : Ambient K I →ₗ[K] Slots K)
    (hu : Spec φ u θ) (hz : Spec φ z y) :
    Pass φ (fun x => (LiftDet.completeMap j q (pack a η (u x) b (z x))).det)
      (LiftDet.completeMap j q (pack a η θ b y)).det := by
  apply Spec.determinant
  intro v
  exact (pack_spec a η b hu hz (q v)).add (Spec.const _ (v-j (q v)))

theorem bottom_spec (a : Square K I) (η : V K) (E : Model a η)
    (b : Many (Word K I)) (j : Slots K →ₗ[K] Ambient K I) (q : Ambient K I →ₗ[K] Slots K)
    (hu : Spec φ u θ) (hz : Spec φ z y) :
    Pass φ (fun x => (LiftDet.bottom j q E (assembly a η b) (target a η (u x)) (weight (z x))).det)
      (LiftDet.bottom j q E (assembly a η b) (target a η θ) (weight y)).det := by
  apply Spec.determinant
  rintro ⟨v,w⟩
  let s := E (q v,w)
  exact ((Spec.const _ (assembly a η b s)).pair (target_spec a η hu s)).add
    ((weight_spec hz (v-j (q v))).pair (Spec.const _ (0:Values K)))


end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.top_spec
#print axioms Length39.DoubleColumn.bottom_spec
