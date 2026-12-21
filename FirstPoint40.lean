module

public import NoPoint40
public import ZeroClasses40

@[expose] public section

/-! In an extension of the output code orthogonal to the base,
a whole multiplier class cannot be an independent component.
In a smaller subspace any active such component uses rank-one inputs. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace FirstFlags
open High39.Growth
open scoped Classical
variable {E L : Submodule K (I → K)} {G : Set I}

theorem proj_pair (tr : Triples a η) (size : G.ncard ≤ 3)
    (y : I → K) (early : coordinateProjection K G y ∈ coordinateOrthogonal (B0 a η))
    (B : M4 K) :
    ∑ i, (coordinateProjection K G y) i * a.toCoefficients.beta B i = 0 := by
  obtain ⟨x,hx,eq⟩ := project_beta tr (show B0 a η ≤ B0 a η from le_rfl) G (Or.inr size) B
  have he : (coordinateProjection K G y) ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans (early x hx)
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ G
  · have e : x j = a.toCoefficients.beta B j := by simpa [hj] using congrFun eq j
    rw [e]
  simp [hj]

theorem small [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (same : High39.Last.Class a η G) (i : I) (hi : i ∈ G) : G.ncard ≤ 3 :=
  Four.small_class rect A i hi (fun j hj v => same i hi j hj _ (words_mem a η v))

theorem no_block [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (base : a.toCoefficients.gamma.range ≤ L) (orth : L ≤ coordinateOrthogonal (B0 a η))
    (i : I) (same : High39.Last.Class a η (coordinateComponent L i)) : False := by
  let G := coordinateComponent L i
  have hi : i ∈ G := mem_coordinateComponent_self L i
  have size : G.ncard ≤ 3 := small A rect same i hi
  apply DualGrowth.no_beta_part (a:=a) A.size G i hi
  intro B
  ext r s
  let C : M4 K := Matrix.single s r 1
  let y := a.toCoefficients.gamma C
  have hz : coordinateProjection K G y ∈ L :=
    coordinateComponent_stable L i _ (base ⟨C,rfl⟩)
  have kill := proj_pair A.triples size y (orth hz) B
  rw [gammaOut,Fintype.linearCombination_apply,Matrix.sum_apply,Matrix.zero_apply,← kill]
  apply Finset.sum_congr rfl
  intro j _
  have eq : y j = a.W j r s := by
    change trace (a.W j * Matrix.single s r 1) = _
    simp [trace, Matrix.mul_apply, Matrix.single_apply,ite_and]
  by_cases hj : j ∈ G <;> simp [hj,eq,mul_comm]

theorem active_rank [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (orth : E ≤ coordinateOrthogonal (B0 a η))
    (i : I) (same : High39.Last.Class a η (coordinateComponent E i))
    (live : active E i) : (a.U i).rank ≤ 1 := by
  by_contra! hi
  let G := coordinateComponent E i
  obtain ⟨y,hy,yn⟩ := live
  have inc : i ∈ G := mem_coordinateComponent_self E i
  have size : G.ncard ≤ 3 := small A rect same i inc
  apply Four.beta_relation a A.size _ (proj_pair A.triples size y
    (orth (coordinateComponent_stable E i y hy))) i (by simpa [inc] using yn)
  intro j hj
  have mem : j ∈ G := by by_contra h; simp [h] at hj
  exact wide_constant A.win.prep i hi j (same i inc j mem)

end FirstFlags
end
end Length39
#print axioms Length39.FirstFlags.active_rank
#print axioms Length39.FirstFlags.no_block
