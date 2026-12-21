module

public import Sheet40
public import PlaneColumns40

@[expose] public section

/-! Two rows of an incident chart annihilate the column pairs obtained
from second-conductor words on the plane they span. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {x y : V K}

theorem chart_raw (G : Low (a.rescale c) η J R f) :
    raw a η f = physical a η J := by
  rw [raw,dirs,← chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf,← LinearMap.range_comp]
  rfl

theorem beta_pair {z : I → K} (h : words a η x * z ∈ B0 a η) :
    a.toCoefficients.beta (block a η z x) = words a η x * z := by
  obtain ⟨A,_,e⟩ := h
  change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (words a η x * z)) = _
  rw [← e,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

theorem cross (u v : P3 K) (d : D3 a η J) {z : I → K}
    (h : words a η (u ᵥ* J) * z ∈ B0 a η) (k : words a η (v ᵥ* J) * z ∈ B0 a η) :
    first a η J d u * block a η z (v ᵥ* J) = first a η J d v * block a η z (u ᵥ* J) := by
  rw [a.rotate.exact_formula, a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (block a η z _) i * a.toCoefficients.gamma (first a η J d u) i) • a.U i =
    (a.toCoefficients.beta (block a η z _) i * a.toCoefficients.gamma (first a η J d v) i) • a.U i
  rw [beta_pair h,beta_pair k,gamma_first,gamma_first]
  change ((word a η J v i * z i) * (word a η J u i * d.val i)) • a.U i =
    ((word a η J u i * z i) * (word a η J v i * d.val i)) • a.U i
  congr 1
  ring

theorem value_pair (G : Low (a.rescale c) η J R f) (hx : f ⬝ᵥ x = 0) (hy : f ⬝ᵥ y = 0)
    {X : M4 K} (hX : X ∈ sheet a η f) {z : I → K}
    (h : words a η x * z ∈ B0 a η) (k : words a η y * z ∈ B0 a η) :
    (x ᵥ* X) ᵥ* block a η z y = (y ᵥ* X) ᵥ* block a η z x := by
  obtain ⟨A,m,B,l,rfl⟩ := Submodule.mem_sup.mp hX
  obtain ⟨s,rfl⟩ := mem_fibres.mp l
  rw [vecMul_add,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_comm x,hx,
    dotProduct_comm y,hy,zero_smul,add_zero,add_zero]
  obtain ⟨u,rfl⟩ := (chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf).ge hx
  obtain ⟨v,rfl⟩ := (chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf).ge hy
  rw [chart_raw G,span_first] at m
  simp only [vecMulLinear_apply] at *
  clear hX
  induction m using Submodule.span_induction with
  | mem Y m =>
    obtain ⟨⟨d,t⟩,rfl⟩ := m
    rw [reciprocity a η J G.rd.core.hη d u t,reciprocity a η J G.rd.core.hη d v t,
      vecMul_vecMul,vecMul_vecMul,cross u v d h k]
    simp only [vecMul_vecMul,Matrix.mul_assoc]
  | zero => simp
  | add X Y _ _ a b => simp only [vecMul_add,add_vecMul,a,b]
  | smul c X _ a => simp only [vecMul_smul,smul_vecMul,a]

abbrev Pair (K : Type*) := V K × V K
def alt : Pair K →ₗ[K] Dual K (Pair K) where
  toFun p := (((dotProductBilin K K).flip p.2).comp (LinearMap.fst K _ _)) -
    (((dotProductBilin K K).flip p.1).comp (LinearMap.snd K _ _))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro p
    change p.1 ⬝ᵥ (x.2 + y.2) - p.2 ⬝ᵥ (x.1 + y.1) =
      p.1 ⬝ᵥ x.2 - p.2 ⬝ᵥ x.1 + (p.1 ⬝ᵥ y.2 - p.2 ⬝ᵥ y.1)
    rw [dotProduct_add,dotProduct_add]
    abel
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro p
    change p.1 ⬝ᵥ (c • x.2) - p.2 ⬝ᵥ (c • x.1) = c • (p.1 ⬝ᵥ x.2 - p.2 ⬝ᵥ x.1)
    rw [dotProduct_smul,dotProduct_smul,smul_sub]

theorem eval_pair (G : Low (a.rescale c) η J R f) (hx : f ⬝ᵥ x = 0) (hy : f ⬝ᵥ y = 0)
    {X : M4 K} (hX : X ∈ sheet a η f) :
    alt (x ᵥ* X,y ᵥ* X) ∈ (planeColumns a η x y).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  apply (show planeColumns a η x y ≤ (alt (x ᵥ* X, y ᵥ* X)).ker from ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨z,h,k,t,rfl⟩
  change (block a η z x *ᵥ t) ⬝ᵥ (y ᵥ* X) - (block a η z y *ᵥ t) ⬝ᵥ (x ᵥ* X) = 0
  rw [dotProduct_comm,dotProduct_comm (block a η z y *ᵥ t),dotProduct_mulVec,dotProduct_mulVec,
    value_pair G hx hy hX h k,sub_self]

theorem alt_inj : Function.Injective (alt (K:=K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  have hx : x = 0 := by
    by_contra nx
    obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ nx
    have e : (0 : V K) ⬝ᵥ y - t ⬝ᵥ x = 0 := DFunLike.congr_fun h (0,t)
    simp [ht] at e
  have hy : y = 0 := by
    by_contra ny
    obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ ny
    have e : t ⬝ᵥ y - (0 : V K) ⬝ᵥ x = 0 := DFunLike.congr_fun h (t,0)
    simp [ht] at e
  exact Prod.ext hx hy

end Glue
end
end Length39.Small

