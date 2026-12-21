module

public import RankObstruction40

@[expose] public section

/-! Applying the symmetrizer obstruction on a normalized chart. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {n : ℕ}

theorem column_pair (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f)
    (P : P3 K →ₗ[K] coordinateHyperplane f) (act : ∀ u, (P u).val = u ᵥ* J)
    (G : coordinateHyperplane f →ₗ[K] V K) (h : G ∈ projectedMaps a η f) :
    Square39.compatible (a.rescale c) η J (G.comp P) := by
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨z,hz,y,rfl⟩ := hx
    let Z : atZ a η f := ⟨z,hz⟩
    have eq : ((High39.Last.column a η z y).comp (coordinateHyperplane f).subtype).comp P =
        Square39.column (a.rescale c) η J (changeWords a η f c J R fn rd Z) y := by
      apply LinearMap.ext
      intro u
      change block a η z (P u).val *ᵥ y =
        second (a.rescale c) η J (changeWords a η f c J R fn rd Z) u *ᵥ y
      rw [act,block_chart]
    exact eq.symm ▸ column_compatible _ _ _ rd.core.hη _ _
  | zero =>
    intro C hm u v
    change u ᵥ* C ⬝ᵥ (0 : V K) = v ᵥ* C ⬝ᵥ (0 : V K)
    rw [dotProduct_zero,dotProduct_zero]
  | add x y _ _ ix iy =>
    intro C hm u v
    change u ᵥ* C ⬝ᵥ (x.comp P v + y.comp P v) = v ᵥ* C ⬝ᵥ (x.comp P u + y.comp P u)
    rw [dotProduct_add,dotProduct_add,ix _ hm,iy _ hm]
  | smul t x _ ix =>
    intro C hm u v
    change u ᵥ* C ⬝ᵥ (t • x.comp P v) = v ᵥ* C ⬝ᵥ (t • x.comp P u)
    rw [dotProduct_smul,dotProduct_smul,ix _ hm]

local instance (a : Square K I) (η f : V K) : AddCommGroup (projectedMaps a η f) :=
  Submodule.addCommGroup (R:=K) _

theorem chart_pair (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f) :
    ∃ T : projectedMaps a η f →ₗ[K] P3 K →ₗ[K] V K, Function.Injective T ∧
      Symmetrizes (chartEval (a.rescale c) η J) T := by
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro u
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  have cover : Function.Surjective P := by
    intro x
    have mem : x.val ∈ J.vecMulLinear.range := by
      rw [chart_image _ fn _ _ rd.core.hR rd.hf]
      exact x.property
    obtain ⟨v,hv⟩ := mem
    exact ⟨v,Subtype.ext hv⟩
  let T : projectedMaps a η f →ₗ[K] P3 K →ₗ[K] V K :=
    { toFun := fun G => G.val.comp P
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  refine ⟨T,?_,?_⟩
  · intro x y e
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := cover z
    exact DFunLike.congr_fun e u
  intro x C u v
  exact column_pair fn rd P (fun _ => rfl) _ x.property C.val C.property u v

theorem chart_fixed [IsAlgClosed K] (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f)
    (high : 3 ≤ finrank K (projectedMaps a η f))
    (big : ∀ v : P3 K, v ≠ 0 → 3 ≤ finrank K (evalH (a.rescale c) η J v).range) :
    ∃ L : Submodule K (V K), finrank K L = 3 ∧
      ∀ C ∈ projected (a.rescale c) η J, ∀ v, v ᵥ* C ∈ L := by
  obtain ⟨T,inj,pair⟩ := chart_pair fn rd
  have cap : ∀ v : P3 K, v ≠ 0 → 3 ≤ finrank K (chartEval (a.rescale c) η J v).range := big
  obtain ⟨y,yn,hit⟩ := fixed_when_high (K:=K) (X:=P3 K) (H:=projectedMaps a η f)
    (B:=chartEval (a.rescale c) η J) (T:=T) (by simp [P3]) high inj cap pair
  refine ⟨coordinateHyperplane y,Nat.add_right_cancel (hyper_dim _ yn),?_⟩
  intro C hc v
  have mem : v ᵥ* C ∈ (chartEval (a.rescale c) η J v).range := ⟨⟨C,hc⟩,rfl⟩
  change y ⬝ᵥ (v ᵥ* C) = 0
  rw [dotProduct_comm]
  exact hit v _ mem

theorem column_limits [IsAlgClosed K] (rect : RectBound K 3 33)
    (fn : f ≠ 0) (G : Good (a.rescale c) η J R f n)
    (high : 3 ≤ finrank K (projectedMaps a η f)) :
    finrank K (projected (a.rescale c) η J) ≤ 5 ∧
      (finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) ≤ 20 →
        finrank K (projected (a.rescale c) η J) ≤ 4) := by
  let b := a.rescale c
  let A := M3 b η J * B0 b η
  let E := projected b η J
  have cost : finrank K A ≤ 23 := (projected_budget G.rd.core G.size).2.2.1
  suffices finrank K E ≤ 4 ∨ (finrank K E ≤ 5 ∧ 21 ≤ finrank K A) by
    change finrank K E ≤ 5 ∧ (finrank K A ≤ 20 → finrank K E ≤ 4)
    omega
  by_contra! bad
  have row : ∀ v : P3 K, v ≠ 0 → 3 ≤ finrank K (evalH b η J v).range := by
    intro v vn
    have low := Rank38.row_cap b η J R G.rd.core v vn
    have up := chart_upper b η J G.rd.core.hη
    have d := (evalH b η J v).finrank_range_add_finrank_ker
    change _ ≤ 12 + finrank K A at up
    change _ + _ = finrank K E at d
    omega
  obtain ⟨L,dl,hL⟩ := chart_fixed fn G.rd high row
  have grow := fixed_growth rect G.rd G.size G.safe L (by omega) dl.le
  have size := product_space _ _ _ R G.rd.core L hL
  change 3 * finrank K E + _ ≤ finrank K A at size
  omega

end
end Length39.Three
#print axioms Length39.Three.column_limits
