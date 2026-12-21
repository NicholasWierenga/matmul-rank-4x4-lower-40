module

public import JumpFour39

@[expose] public section

/-! If a six-dimensional space of words evaluates into a
two-dimensional column space then the evaluated words fill
the corresponding six-dimensional matrix code. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


abbrev chartRow (a : Square K I) (η f : V K) (w : coordinateHyperplane f) :=
  (LinearMap.applyₗ (M₂:=V K) w).domRestrict (projectedMaps a η f)

theorem alive_product (G : Window a η S n)
    (p : coordinateHyperplane f) (live : Live a η p.val) :
    ∀ m ∈ dirs a η f, ∀ z ∈ atZ a η f, m*z = 0 → m = 0 ∨ z = 0 := by
  rintro _ ⟨u,hu,rfl⟩ z hz h
  by_cases un : u = 0
  · exact Or.inl (by rw [un,map_zero])
  have hp := (atZ_iff a η f z).mp hz p.val p.property
  have mn : words a η u ≠ 0 := fun e => un (words_injective a η G.prep.hη
    (e.trans (map_zero _).symm))
  have e : words a η u * (words a η p.val * z) = 0 := by rw [mul_left_comm,h,mul_zero]
  have eq := (G.prep.hnz _ (words_mem _ _ u) _ hp e).resolve_left mn
  right
  funext i
  exact (mul_eq_zero.mp (congrFun eq i)).resolve_left (live i)

theorem blocked_row (z : I → K) (hz : z ∈ atZ a η f)
    (w : coordinateHyperplane f) :
    words a η w.val * z ∈ smallCode a η (coordinateOrthogonal (chartRow a η f w).range) := by
  let B := block a η z w.val
  let R := B.vecMulLinear.codRestrict (coordinateHyperplane η)
    (fun x => (mem_matricesInto _ _).mp (block_mem a η hz w.property) ⟨x,rfl⟩)
  refine ⟨R,?_,?_⟩
  · change R ∈ smallRows η (coordinateOrthogonal (chartRow a η f w).range)
    rw [smallRows,Submodule.mem_iInf]
    intro v
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact blocked_matrix (fun y => v.property _ ⟨⟨_,projected_in hz y⟩,rfl⟩)
  have e : (coordinateHyperplane η).subtype.comp R = rowLinearEquiv B := by
    rw [rowLinearEquiv_apply];rfl
  change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp R)) = _
  rw [e,LinearEquiv.symm_apply_apply]
  exact block_beta a η hz w.property

theorem occupied_code (G : Window a η S 6) (hf : f ∈ S)
    (p : coordinateHyperplane f) (live : Live a η p.val)
    (w : coordinateHyperplane f) (wn : w ≠ 0) (low : finrank K (chartRow a η f w).range ≤ 2) :
    (atZ a η f).map (LinearMap.mulLeft K (words a η w.val)) =
      smallCode a η (coordinateOrthogonal (chartRow a η f w).range) ∧
    finrank K (coordinateOrthogonal (chartRow a η f w).range) = 2 := by
  let L := coordinateOrthogonal (chartRow a η f w).range
  let T := (LinearMap.mulLeft K (words a η w.val)).domRestrict (atZ a η f)
  have nz : words a η w.val ≠ 0 := fun e => wn (Subtype.ext (words_injective a η G.prep.hη
    (e.trans (map_zero _).symm)))
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro z e
    exact Subtype.ext ((alive_product G p live _ ⟨_,w.property,rfl⟩ _ z.property e).resolve_left nz)
  have dim : finrank K T.range = 6 := (LinearMap.finrank_range_of_inj inj).trans (G.dim _ hf)
  have sub : T.range ≤ smallCode a η L := by
    rintro _ ⟨z,rfl⟩
    exact blocked_row _ z.property w
  have hi := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η G.prep.hη L)
  have big : 2 ≤ finrank K L := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ i : ℕ, i≤2 → 2 ≤ 4-i by intros;omega) _ low
  have le := dim.ge.trans ((Submodule.finrank_mono sub).trans hi)
  have dl : finrank K L = 2 := (show ∀ i : ℕ, 2 ≤ i → 6 ≤ (4-i)*3 → i = 2 by intros;omega) _ big le
  rw [dl] at hi
  rw [← LinearMap.range_domRestrict]
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (hi.trans dim.ge),dl⟩

end
end Length39.Section
