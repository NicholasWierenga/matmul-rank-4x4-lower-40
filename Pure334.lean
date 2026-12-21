module

public import Injection334

@[expose] public section

/-! In the codimension-one case, every compatible map times some
nonzero row belongs to the physical second conductor. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

local instance : AddCommGroup (compatible a η) :=
  Submodule.addCommGroup (R := K) (M := Col K) _
local instance : AddCommGroup (ambient a η) :=
  Submodule.addCommGroup (R := K) (M := P K →ₗ[K] compatible a η) _
abbrev Input (_n : Normal a η) := ↥(ambient a η)

def productRow (n : Normal a η) (D : compatible a η) :
    coordinateHyperplane η →ₗ[K] Input a η n where
  toFun g := ⟨(dotProductBilin K K g.val).smulRight D,by
    change (g.val ⬝ᵥ η) • D = 0
    rw [dotProduct_comm,show η ⬝ᵥ g.val = 0 from g.property,zero_smul]⟩
  map_add' g h := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ((g.val+h.val) ⬝ᵥ v) • D = (g.val ⬝ᵥ v) • D + (h.val ⬝ᵥ v) • D
    rw [add_dotProduct,add_smul]
  map_smul' c g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ((c • g.val) ⬝ᵥ v) • D = c • (g.val ⬝ᵥ v) • D
    rw [smul_dotProduct,smul_eq_mul,mul_smul]

def inside (n : Normal a η) : Z a η →ₗ[K] Input a η n :=
  (family a η n).codRestrict _ (fun z => family_range a η n ⟨z,rfl⟩)

def escape (n : Normal a η) : Input a η n →ₗ[K] (Input a η n ⧸ (inside a η n).range) :=
  (inside a η n).range.mkQ

theorem escape_zero (n : Normal a η) (D : compatible a η) (g : coordinateHyperplane η)
    (h : escape a η n (productRow a η n D g) = 0) :
    ∃ z : Z a η, ∀ u, second a η z u = vecMulVec (D.val u) g.val := by
  obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  have hz' : family a η n z = (dotProductBilin K K g.val).smulRight D :=
    congrArg Subtype.val hz
  refine ⟨z,?_⟩
  intro u
  ext i j
  have q : second a η z u *ᵥ Pi.single j 1 = (g.val ⬝ᵥ Pi.single j (1 : K)) • D.val u := by
    rw [← family_apply a η n,hz']
    rfl
  simpa [vecMulVec,mul_comm] using congrFun q i

variable [IsAlgClosed K] (w : Window a η) (hz : finrank K (Z a η) = 3)
include w hz

theorem escape_dim : finrank K (Input a η w.toNormal ⧸ (inside a η w.toNormal).range) ≤ 1 := by
  have inj : Function.Injective (inside a η w.toNormal) :=
    fun _ _ h => family_inj a η w.toNormal (congrArg Subtype.val h)
  have d := ambient_dim a η w.toNormal
  rw [three_dim a η w hz] at d
  rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj inj,hz]
  exact Nat.sub_le_iff_le_add.mpr d

theorem pure (D : Col K) (hd : D ∈ compatible a η) :
    ∃ g : P K, g ≠ 0 ∧ g ⬝ᵥ η = 0 ∧ ∃ z : Z a η, ∀ u, second a η z u = vecMulVec (D u) g := by
  let T := (escape a η w.toNormal).comp (productRow a η w.toNormal ⟨D,hd⟩)
  have ne : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    ((escape_dim a η w hz).trans_lt (by rw [dimF η w.nonzero]; decide))
  obtain ⟨g,hg,gn⟩ := T.ker.ne_bot_iff.mp ne
  exact ⟨g.val,fun h => gn (Subtype.ext h),(dotProduct_comm _ _).trans g.property,
    escape_zero a η w.toNormal ⟨D,hd⟩ g hg⟩

end
end Rank334

#print axioms Rank334.pure
