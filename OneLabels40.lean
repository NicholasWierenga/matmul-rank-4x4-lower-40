module

public import OnePencil40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

namespace Pencil
variable (P : Pencil a η S)

abbrev m := word a η P.J
abbrev erase := {i : I | ∀ u, P.m u i = 0}
abbrev k := P.erase.ncard
abbrev M := P.m.range
abbrev cost := finrank K (P.M * a.toCoefficients.gamma.range)
def aligned := ∀ i ∈ P.erase, ∀ x : V K, P.s ⬝ᵥ x = 0 → x ᵥ* a.W i = 0

theorem at_row (u : P3 K) : P.m u = words a η (P.J.vecMulLinear u) := rfl

theorem mask (i : I) : i ∈ P.erase ↔ ∀ v, P.p ⬝ᵥ v = 0 → words a η v i = 0 := by
  constructor
  · intro h v hv
    obtain ⟨u,rfl⟩ := P.image.ge (show v ∈ coordinateHyperplane P.p from hv)
    exact h u
  exact fun h u => h (P.J.vecMulLinear u) (P.image.le ⟨u,rfl⟩)

theorem weight (i : I) (hi : i ∈ P.erase) (v : V K) :
    words a η v i = (P.p ⬝ᵥ v) * words a η P.t i := by
  obtain ⟨u,hu⟩ := P.decompose v
  have h := congrFun (congrArg (words a η) hu) i
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show words a η (P.J.vecMulLinear u) i = 0
    from hi u,zero_add] at h
  exact h

theorem weight_ne (i : I) (hi : i ∈ P.erase) : words a η P.t i ≠ 0 := by
  obtain ⟨x,hx⟩ := unit_row P.A.data.win.prep
  intro h
  have e := P.weight i hi x
  rw [hx,h,mul_zero,Pi.one_apply] at e
  exact one_ne_zero e

theorem same : Class a η P.erase := by
  obtain ⟨x,hx⟩ := unit_row P.A.data.win.prep
  intro i hi j hj
  have w := (P.weight i hi x).symm.trans ((show words a η x i = words a η x j by rw [hx];rfl).trans
    (P.weight j hj x))
  have n : P.p ⬝ᵥ x ≠ 0 := by
    intro h
    have z := P.weight i hi x
    rw [hx,h,zero_mul,Pi.one_apply] at z
    exact one_ne_zero z
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨v,hv⟩ := hyperplaneInput_surjective η P.A.data.win.prep.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η v).val = B from congrArg Subtype.val hv]
  change words a η v i = words a η v j
  rw [P.weight i hi,P.weight j hj,mul_left_cancel₀ n w]

theorem few [Infinite K] : P.k ≤ 3 := by
  rcases P.erase.eq_empty_or_nonempty with eq|⟨i,hi⟩
  · unfold k; rw [eq,Set.ncard_empty];decide
  rcases Four.split P.same P.A.rect P.A.data.win.prep P.A.data.size i hi with h|h
  · exact proportional_three a P.A.rect P.A.data.win.prep.hn P.A.data.size P.erase (a.U i)
      (fun j hj => ⟨1,by rw [one_smul,h j hj]⟩)
  exact h.trans (by decide)

theorem column_eq (h : P.aligned) (i : I) (hi : i ∈ P.erase) :
    ∃ r, a.W i = vecMulVec P.s r := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ P.sn
  refine ⟨u ᵥ* a.W i,?_⟩
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMulVec]
  have e := h i hi (x - (x ⬝ᵥ P.s) • u) (by
    rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, hu, smul_eq_mul, mul_one, sub_self])
  rw [sub_vecMul,smul_vecMul,sub_eq_zero] at e
  exact e

theorem aligned_two [Infinite K] (h : P.aligned) : P.k ≤ 2 := by
  have hn := P.A.data.win.prep.hn
  apply line_two a.rotate.rotate P.A.rect
    (fun i => ⟨(hn i).2.2,(hn i).1,(hn i).2.1⟩) P.A.data.size.le _ _ (finrank_span_singleton P.sn)
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨r,e⟩ := P.column_eq h i hi
  change x ᵥ* (a.W i).transpose ∈ _
  rw [vecMul_transpose,e,vecMulVec_mulVec,op_smul_eq_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

open High39.Tests
theorem dual_cut [IsAlgClosed K] : P.cost ≤ 21 ∧ (P.cost = 21 → P.aligned) := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let F := WideFour.view (coordinateHyperplane P.p) ⊤
  let T := F.comp (dualTest a η)
  let G := Submodule.span K ({tensor P.p P.s} : Set (Maps K))
  let _ : AddCommGroup G := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K G = 1 := finrank_span_singleton (by
    intro z
    have e : (P.p ⬝ᵥ P.t) • P.s = 0 := DFunLike.congr_fun z P.t
    rw [P.ht,one_smul] at e
    exact P.sn e)
  have into : G ≤ fullMaps a η := (Submodule.span_singleton_le_iff_mem _ _).mpr P.mem
  have all := include_all a η (fullZ a η) (LinearMap.id : End K (V K))
    (fun y hy u => beta_realize a η ⟨y,hy⟩ u) P.A.data.win.prep.hη G into
  have reads : (pack G).range ≤ (dualTest a η).range := by
    intro x hx
    obtain ⟨Y,hY,e⟩ := all (Submodule.mem_sup_left hx)
    exact (show Y = x from e) ▸ hY
  have vanish : (pack G).range ≤ F.ker := by
    rintro _ ⟨g,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext u x i
    change (g i).val u.val ⬝ᵥ x.val = 0
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp (g i).property
    rw [← h,LinearMap.smul_apply]
    change (c • ((P.p ⬝ᵥ u.val) • P.s)) ⬝ᵥ x.val = 0
    rw [show P.p ⬝ᵥ u.val = 0 from u.property,zero_smul,smul_zero,zero_dotProduct]
  have inc : (pack G).range ≤ (dualTest a η).range ⊓ F.ker := le_inf reads vanish
  have four : finrank K (pack G).range = 4 := by
    rw [LinearMap.finrank_range_of_inj (pack_inj G),finrank_pi_fintype]
    simp [dim]
  have loss := Submodule.finrank_mono inc
  rw [four] at loss
  have bound := count_kernel F (dualTest a η).range
  rw [← LinearMap.range_comp] at bound
  have high := bound.le.trans P.narrow_dual
  have dimT := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,P.A.data.size] at dimT
  have le : P.M * a.toCoefficients.gamma.range ≤ coordinateOrthogonal T.ker := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨C,rfl⟩
    exact WideFour.viewed (a:=a) (η:=η) (R:=⊤) (P.image.le ⟨u,rfl⟩)
      ⟨⟨C,(mem_matricesInto _ _).mpr le_top⟩,rfl⟩
  have lim := Submodule.finrank_mono le
  rw [finrank_coordinateOrthogonal,P.A.data.size,← Nat.eq_sub_of_add_eq dimT] at lim
  have cap : P.cost + finrank K ↥((dualTest a η).range ⊓ F.ker) ≤ 25 :=
    (Nat.add_le_add lim le_rfl).trans high
  refine ⟨?_,?_⟩
  · exact (show ∀ x y : ℕ, x+y ≤ 25 → 4 ≤ y → x ≤ 21 by omega) _ _ cap loss
  intro eq i hi x hx
  have eqp := Submodule.eq_of_le_of_finrank_le inc (by rw [four];exact (show ∀ x y : ℕ, x+y ≤ 25 → x = 21 → y ≤ 4 by omega) _ _ cap eq)
  let y := dualTest a η (Pi.single i 1)
  have hy : y ∈ F.ker := by
    apply LinearMap.mem_ker.mpr
    funext u z
    change readAt u.val z.val (dualTest a η (Pi.single i 1)) = 0
    rw [atom,(P.mask i).mp hi _ u.property,zero_smul]
  obtain ⟨g,hg⟩ := eqp.ge (show y ∈ (dualTest a η).range ⊓ F.ker from ⟨⟨_,rfl⟩,hy⟩)
  have z : readAt P.t x (pack G g) = 0 := by
    funext j
    change (g j).val P.t ⬝ᵥ x = 0
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (g j).property
    rw [← hc,LinearMap.smul_apply]
    change (c • ((P.p ⬝ᵥ P.t) • P.s)) ⬝ᵥ x = 0
    rw [P.ht,one_smul,smul_dotProduct,hx,smul_zero]
  rw [hg] at z
  unfold y at z
  rw [atom] at z
  exact (smul_eq_zero.mp z).resolve_left (P.weight_ne i hi)

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.dual_cut
