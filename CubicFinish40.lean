module

public import CubicFind40
public import NoDual26

@[expose] public section

/-! Vanishing of the alternating products gives a full
second word supported on one physical row. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}

namespace Split
variable (A : Split a η S g q)
include A


def crossMap (h : F η) (x : V K) : V K →ₗ[K] I → K :=
  ((LinearMap.mulLeft K (words a η x)).comp
      (a.toCoefficients.beta.comp ((vecMulVecBilin K K).flip h.val))).comp A.T.toLinearMap -
  (LinearMap.mulRight K (col a (A.T x) h.val)).comp (words a η)

theorem all_four {h : F η} {x : V K}
    (a0 : A.cross x (A.u 0) h = 0) (a1 : A.cross x (A.u 1) h = 0)
    (a2 : A.cross x (A.u 2) h = 0) (aw : A.cross x A.w h = 0) :
    ∀ y, A.cross x y h = 0 :=
  fun y => A.from_four (A.crossMap h x).ker a0 a1 a2 aw y

theorem all [IsAlgClosed K] : ∃ h : F η, h ≠ 0 ∧ ∀ x y, A.cross x y h = 0 := by
  obtain ⟨h,hn,p,q,r,s,t,u⟩ := A.special
  have rev (x y : V K) (e : A.cross x y h = 0) : A.cross y x h = 0 := by
    rw [A.skew y x,e,neg_zero]
  have self (x : V K) : A.cross x x h = 0 := by rw [cross_val,sub_self]
  have a0 := A.all_four (self _) s t (rev _ _ p)
  have a1 := A.all_four (rev _ _ s) (self _) u (rev _ _ q)
  have a2 := A.all_four (rev _ _ t) (rev _ _ u) (self _) (rev _ _ r)
  have aw := A.all_four p q r (self _)
  exact ⟨h,hn,fun x => A.all_four (rev _ _ (a0 x)) (rev _ _ (a1 x))
    (rev _ _ (a2 x)) (rev _ _ (aw x))⟩

theorem simple [IsAlgClosed K] :
    ∃ (h : F η) (z : fullZ a η), h ≠ 0 ∧ z ≠ 0 ∧
      ∀ u, realize a η z u = vecMulVec (A.T u) h.val := by
  obtain ⟨h,hn,kill⟩ := A.all
  obtain ⟨v,hv⟩ := unit_row A.base.win.prep
  let y := col a (A.T v) h.val
  have hit (u : V K) : words a η u * y = col a (A.T u) h.val := by
    have e := kill u v
    rw [cross_val,hv,one_mul] at e
    exact sub_eq_zero.mp e
  have mem : y ∈ fullZ a η := by
    apply (fullZ_iff _ _ A.base.win.prep.hη y).mpr
    intro u
    rw [hit]
    exact line_mem _ ⟨h,rfl⟩
  let z : fullZ a η := ⟨y,mem⟩
  have correct (u) : realize a η z u = vecMulVec (A.T u) h.val :=
    a.beta_injective ((beta_realize a η z u).trans (hit u))
  refine ⟨h,z,hn,?_,correct⟩
  intro e
  have zero : vecMulVec (A.T A.w) h.val = 0 := by
    apply a.beta_injective
    rw [← correct,beta_realize,e,map_zero,Submodule.coe_zero,mul_zero]
  have non : A.T A.w ≠ 0 := fun t => A.wn (A.T.injective (t.trans A.T.map_zero.symm))
  exact hn (Subtype.ext (((outerProduct_eq_zero_iff _ _).mp zero).resolve_left non))

theorem impossible [IsAlgClosed K] (small : finrank K (dualTest a η).ker ≤ 15) : False := by
  obtain ⟨h,z,hn,zn,rep⟩ := A.simple
  have low := DoubleColumn.low_row (DoubleColumn.scene_of_data A.base A.rect) small z zn
  have sub : coordinateHyperplane h.val ≤ coordinateOrthogonal (DoubleColumn.rowSub z) := by
    intro x hx
    apply DoubleColumn.kill_row
    intro v
    rw [rep,vecMulVec_mulVec,show h.val ⬝ᵥ x = 0 from hx,op_smul_eq_smul,zero_smul]
  have high := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at high
  have d : finrank K (coordinateHyperplane h.val) = 3 :=
    Nat.add_right_cancel (hyper_dim _ (fun e => hn (Subtype.ext e)))
  rw [d] at high
  exact (show ∀ m : ℕ,2 ≤ m → 3 ≤ 4-m → False by omega) _ low high


end Split

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Split.impossible
