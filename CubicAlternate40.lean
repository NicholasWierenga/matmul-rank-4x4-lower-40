module

public import CubicSplit40

@[expose] public section

/-! The two families of alternating relations used in the
nine-dimensional comparison. -/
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


abbrev F (η : V K) := coordinateHyperplane η

def act (x y : V K) : F η →ₗ[K] I → K :=
  (FiveFour.times a η x).comp (line a η (A.T y))

def cross (x y : V K) : F η →ₗ[K] I → K := A.act x y - A.act y x

theorem cross_val (x y : V K) (h : F η) : A.cross x y h =
    words a η x * col a (A.T y) h.val - words a η y * col a (A.T x) h.val := rfl

theorem skew (x y : V K) (h : F η) : A.cross x y h = -A.cross y x h := by
  rw [cross_val,cross_val,neg_sub]

theorem symm (x y : V K) (M : M4 K) (hM : M ∈ Rank344.Phys a η) :
    A.T x ⬝ᵥ (y ᵥ* M) = A.T y ⬝ᵥ (x ᵥ* M) := by
  obtain ⟨w,hw⟩ := A.model.C.surjective ⟨M,hM⟩
  rw [← show (A.model.C w).val = M from congrArg Subtype.val hw,A.read,A.read,mul_left_comm]

theorem value (x y : V K) (h : J K 4) : A.T x ⬝ᵥ (y ᵥ* (A.model.C h).val) =
    A.ℓ (A.cubics x * (A.cubics y * h.val)) := A.read x y h

def rot (x y z : V K) : F η →ₗ[K] Relations K I :=
  (edge a η x z).comp (line a η (A.T y)) -
  (edge a η y z).comp (line a η (A.T x)) -
  (edge a η x y).comp (line a η (A.T z))

theorem rot_val (x y z : V K) (h : F η) (r : V K) :
    A.rot x y z h r =
      (x ⬝ᵥ r) • A.cross z y h - (y ⬝ᵥ r) • A.cross z x h - (z ⬝ᵥ r) • A.cross x y h := by
  change edge a η x z (col a (A.T y) h.val) r - edge a η y z (col a (A.T x) h.val) r -
    edge a η x y (col a (A.T z) h.val) r = _
  rw [edge_val,edge_val,edge_val,cross_val,cross_val,cross_val,smul_sub,smul_sub,smul_sub]
  abel

theorem rot_in (x y z : V K) (h : F η) : A.rot x y z h ∈ active a η := by
  have good : Permitted (Rank344.Phys a η)
      (swap x z (A.T y) - swap y z (A.T x) - swap x y (A.T z)) := by
    constructor
    · intro Z hZ
      rw [LinearMap.sub_apply,LinearMap.sub_apply,swap_val,swap_val,swap_val,
        A.symm y z _ (hZ x),A.symm x z _ (hZ y),A.symm y x _ (hZ z)]
      abel
    intro Z hZ
    rw [LinearMap.sub_apply,LinearMap.sub_apply,swap_val,swap_val,swap_val,hZ z x,hZ z y,hZ y x]
    abel
  have inc := seen_active good h
  have eq : A.rot x y z h = pulse a η x z (A.T y) h.val -
      pulse a η y z (A.T x) h.val - pulse a η x y (A.T z) h.val := rfl
  rw [eq,← seen_swap,← seen_swap,← seen_swap]
  exact inc

def slot (x y : V K) : F η →ₗ[K] Relations K I :=
  (edge a η x A.w).comp (line a η (A.T A.t)) -
  (edge a η y A.w).comp (line a η (A.T A.b))

theorem slot_val (x y : V K) (h : F η) (r : V K) (wr : A.w ⬝ᵥ r = 0) :
    A.slot x y h r = (x ⬝ᵥ r) • A.act A.w A.t h - (y ⬝ᵥ r) • A.act A.w A.b h := by
  change edge a η x A.w (col a (A.T A.t) h.val) r - edge a η y A.w (col a (A.T A.b) h.val) r = _
  rw [edge_val,edge_val,wr,zero_smul,zero_smul,sub_zero,sub_zero]
  rfl

theorem slot_in (x y : V K) (dv : A.p ∣ X*A.cubics x - A.cubics y) (h : F η) :
    A.slot x y h ∈ active a η := by
  have good : Permitted (Rank344.Phys a η) (swap x A.w (A.T A.t) - swap y A.w (A.T A.b)) := by
    constructor
    · intro Z hZ
      have off (M : M4 K) (hM : M ∈ Rank344.Phys a η) :
          A.T A.t ⬝ᵥ (A.w ᵥ* M) = 0 ∧ A.T A.b ⬝ᵥ (A.w ᵥ* M) = 0 ∧
          A.T A.t ⬝ᵥ (x ᵥ* M) = A.T A.b ⬝ᵥ (y ᵥ* M) := by
        obtain ⟨v,hv⟩ := A.model.C.surjective ⟨M,hM⟩
        rw [← show (A.model.C v).val = M from congrArg Subtype.val hv,
          value,value,value,value,A.bval,A.tval,A.wval]
        refine ⟨A.kill _ ⟨X*v.val,?_⟩,A.kill _ ⟨v.val,?_⟩,sub_eq_zero.mp ?_⟩
        · linear_combination (X*v.val)*A.prod
        · linear_combination v.val*A.prod
        rw [← map_sub]
        obtain ⟨m,hm⟩ := dv
        apply A.kill
        refine ⟨m*v.val,?_⟩
        linear_combination A.r*v.val*hm + (m*v.val)*A.prod
      rw [LinearMap.sub_apply,swap_val,swap_val,(off _ (hZ x)).1,(off _ (hZ y)).2.1,
        (off _ (hZ A.w)).2.2,sub_self]
    intro Z hZ
    rw [LinearMap.sub_apply,swap_val,swap_val,hZ A.w x,hZ A.w y]
    abel
  have inc := seen_active good h
  have eq : A.slot x y h = pulse a η x A.w (A.T A.t) h.val - pulse a η y A.w (A.T A.b) h.val := rfl
  rw [eq,← seen_swap,← seen_swap]
  exact inc


end Split

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Split.slot_in
#print axioms Length39.Small.Pin.Split.rot_in
