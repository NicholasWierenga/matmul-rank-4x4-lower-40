module

public import RegularSparse40

@[expose] public section

/-! At a sparse pair the common orthogonal is eighteen-dimensional. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


abbrev orthSpace (a : Square K I) (η : V K) := coordinateOrthogonal (allProducts a η)

def secondOb (a : Square K I) (η : V K) :
    (I → K) →ₗ[K] V K →ₗ[K] ((I → K) ⧸ coordinateOrthogonal (B0 a η)) :=
  ((coordinateOrthogonal (B0 a η)).mkQ.compRight K).comp (firstWords a η)

theorem mem_second {z : I → K} :
    z ∈ fibre (secondOb a η) f ↔
      ∀ x, f ⬝ᵥ x = 0 → words a η x * z ∈ coordinateOrthogonal (B0 a η) :=
  ⟨fun h x hx => (Submodule.Quotient.mk_eq_zero _).mp (h x hx),
    fun h x hx => (Submodule.Quotient.mk_eq_zero _).mpr (h x hx)⟩

theorem mem_orthSpace (hn : η ≠ 0) {z : I → K} :
    z ∈ orthSpace a η ↔ ∀ x, words a η x * z ∈ coordinateOrthogonal (B0 a η) := by
  rw [orthSpace,allProducts,coordinateOrthogonal_mul,mem_conductor]
  refine ⟨fun h x => h _ (words_mem _ _ _),?_⟩
  rintro h _ ⟨A,hA,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
  have eq : vecMulVec η u = A := congrArg Subtype.val hu
  rw [← eq]
  exact h u

theorem orth_chart (G : Regular (a.rescale c) η J R f) :
    coordinateOrthogonal (M3 (a.rescale c) η J * B0 (a.rescale c) η) =
      (fibre (secondOb a η) f).map (coordinateScale c).toLinearMap := by
  rw [coordinateOrthogonal_mul]
  ext y
  obtain ⟨z,rfl⟩ := (coordinateScale c).surjective y
  constructor
  · intro h
    refine ⟨z,mem_second.mpr ?_,rfl⟩
    intro x fx
    obtain ⟨u,rfl⟩ : x ∈ J.vecMulLinear.range := by
      rw [chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf]
      exact fx
    rw [← rescale_product a η c]
    exact mem_conductor.mp h _ ⟨u,rfl⟩
  rintro ⟨z',hz',e⟩
  have eq : z' = z := (coordinateScale c).injective e
  subst z'
  apply mem_conductor.mpr
  rintro _ ⟨u,rfl⟩
  change words (a.rescale c) η (u ᵥ* J) * coordinateScale c z ∈ _
  rw [rescale_product]
  exact mem_second.mp hz' _ (by rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero])

theorem RegularCase.orth_lower [Infinite K] (A : RegularCase a η S) (fn : f ≠ 0) :
    19 - finrank K (Rank344.D a η) ≤ finrank K (fibre (secondOb a η) f) := by
  apply fibre_lower (secondOb a η) _ fn
  intro U op ne
  obtain ⟨g,hg,_,c,J,R,G⟩ := A.dense U op ne
  have eq := congrArg (fun M : Submodule K (I → K) => finrank K M) (orth_chart G)
  rw [finrank_coordinateOrthogonal,G.size,LinearEquiv.finrank_map_eq] at eq
  have d := Small.extra_product G.rd.core G.size
  rw [G.d,Small.first_dim_scale] at d
  exact ⟨g,hg.1,by omega⟩

theorem RegularCase.saturated [IsAlgClosed K] (A : RegularCase a η S) :
    finrank K (Rank344.D a η) = 1 ∧ finrank K (orthSpace a η) = 18 := by
  have thin : ¬ PairRich a η := A.no_rich
  unfold PairRich at thin
  push Not at thin
  obtain ⟨r,hr,s,_,small⟩ := thin
  let P := coordinateOrthogonal (plane (words a η r) (words a η s) * B0 a η)
  have cap : finrank K P ≤ 18 := by
    unfold P
    rw [finrank_coordinateOrthogonal,A.data.size]
    exact Nat.sub_le_sub_left (pair_bound A.data.win.prep.hη hr (Nat.le_of_lt_succ small)) _
  obtain ⟨f,_,_,c,J,R,G⟩ := A.dense S A.data.win.line A.data.win.live
  have upper := G.star
  rw [Small.first_dim_scale] at upper
  have all (x) : 19 - finrank K (Rank344.D a η) ≤ finrank K P ∧
      ∀ z ∈ P, words a η x * z ∈ coordinateOrthogonal (B0 a η) := by
    obtain ⟨g,gn,gr,gs,gx⟩ := triple_perp r s x
    have sub : fibre (secondOb a η) g ≤ P := by
      intro z hz
      unfold P
      rw [coordinateOrthogonal_mul,plane_mem]
      exact ⟨mem_second.mp hz _ gr,mem_second.mp hz _ gs⟩
    have low := A.orth_lower gn
    have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
    exact ⟨low.trans_eq (congrArg (fun M : Submodule K (I → K) => finrank K M) eq),
      fun z hz => mem_second.mp (eq.ge hz) _ gx⟩
  have same : orthSpace a η = P := by
    ext z
    rw [mem_orthSpace A.data.win.prep.hη]
    refine ⟨fun h => ?_,fun h x => (all x).2 _ h⟩
    unfold P
    rw [coordinateOrthogonal_mul,plane_mem]
    exact ⟨h r,h s⟩
  have low := (all r).1
  rw [same]
  omega

end
end Length39.Three

#print axioms Length39.Three.RegularCase.saturated

