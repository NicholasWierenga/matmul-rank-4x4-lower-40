module

public import FinitePair40

@[expose] public section

/-! A nonzero full word has at least two physical row directions
when the full dual kernel has at most fifteen dimensions. Thus any
two-column incidence fixes a unique second column modulo η. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


variable {H : Submodule K (V K)}
def rowSub (z : fullZ a η) : Submodule K (V K) :=
  (fullTable a η z).range.map (coordinateHyperplane η).subtype

theorem low_row [Infinite K] (A : Scene a η) (small : finrank K (dualTest a η).ker ≤ 15)
    (z : fullZ a η) (zn : z ≠ 0) : 2 ≤ finrank K (rowSub z) := by
  let F := fullTable a η z
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have ne : F ≠ 0 := fun e => zn (table_inj A.prep (e.trans (map_zero _).symm))
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp ne
  have un : F u ≠ 0 := hu
  by_contra! tiny
  rw [rowSub,Submodule.finrank_map_subtype_eq] at tiny
  have line : Submodule.span K {F u} = F.range := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨u,rfl⟩)
    ((Nat.le_of_lt_succ tiny).trans_eq (finrank_span_singleton un).symm)
  obtain ⟨b,hb⟩ := exists_dotProduct_eq_one _ (show (F u).val ≠ 0 from fun e => un (Subtype.ext e))
  let φ := ((dotProductBilin K K b).domRestrict (coordinateHyperplane η)).comp F
  have pn : φ ≠ 0 := fun e => one_ne_zero (hb.symm.trans (DFunLike.congr_fun e u))
  have eq : F = onlyRow a η (F u) φ := by
    apply LinearMap.ext
    intro v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (line.ge (show F v ∈ F.range from ⟨_,rfl⟩))
    change F v = (b ⬝ᵥ (F v).val) • F u
    rw [← hc,Submodule.coe_smul_of_tower,dotProduct_smul,hb,smul_eq_mul,mul_one]
  let B : Decomposable a η := ⟨A.prep,A.size,A.generic,small,F u,un,φ,pn,z,eq⟩
  exact B.exchange.impossible

theorem kill_row (z : fullZ a η) (x : V K) (kill : ∀ u, realize a η z u *ᵥ x = 0) :
    x ∈ coordinateOrthogonal (rowSub z) := by
  let C := ((dotProductBilin K K x).domRestrict (coordinateHyperplane η)).comp (fullTable a η z)
  obtain ⟨L,hL⟩ := C.exists_extend
  have sub : planeValues a η ≤ L.ker := by
    apply iSup_le
    intro v
    rintro _ ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    refine (DFunLike.congr_fun hL (normalizedRead a η v r)).trans ?_
    change x ⬝ᵥ (fullTable a η z (normalizedRead a η v r)).val = 0
    rw [table_read,dotProduct_comm,← dotProduct_mulVec,kill,dotProduct_zero]
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  change (fullTable a η z w).val ⬝ᵥ x = 0
  rw [dotProduct_comm]
  exact (DFunLike.congr_fun hL w).symm.trans (LinearMap.mem_ker.mp (sub w.property))

namespace Incidence
variable (Q : Incidence a η θ y)

include Q in
theorem full (hn : η ≠ 0) : y ∈ fullZ a η := by
  apply mem_conductor.mpr
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨B,hB⟩
  rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
  obtain ⟨C,hC,e⟩ := Q.hit (u,0)
  change a.toCoefficients.beta C = (words a η u + words a θ 0) * y at e
  rw [map_zero,add_zero] at e
  refine ⟨C,(mem_matricesInto _ _).mpr ?_,e⟩
  exact fun _ hx => ((mem_matricesInto _ _).mp hC hx).1

include Q in
theorem row_eq [Infinite K] (A : Scene a η)
    (small : finrank K (dualTest a η).ker ≤ 15) :
    rowSub (⟨y,Q.full A.prep.hη⟩ : fullZ a η) = pairRows η θ := by
  let z : fullZ a η := ⟨y,Q.full A.prep.hη⟩
  have inside : θ ∈ coordinateOrthogonal (rowSub z) := by
    apply kill_row
    intro v
    obtain ⟨B,hB,e⟩ := Q.hit (v,0)
    change a.toCoefficients.beta B = (words a η v + words a θ 0)*y at e
    rw [map_zero,add_zero] at e
    rw [a.beta_injective ((beta_realize a η z v).trans e.symm)]
    exact (pair_base hB).2
  apply Submodule.eq_of_le_of_finrank_le
  · intro r hr
    refine ⟨?_,(dotProduct_comm θ r).trans (show r ⬝ᵥ θ = 0 from inside _ hr)⟩
    obtain ⟨w,_,rfl⟩ := hr
    exact w.property
  rw [pairRows_dim A.prep.hη Q.out]
  exact low_row A small z (fun e => Q.active (congrArg Subtype.val e))

include Q in
theorem dead_columns [Infinite K] (A : Scene a η)
    (small : finrank K (dualTest a η).ker ≤ 15) (C : M4 K)
    (dead : a.toCoefficients.alpha C * y = 0) (x : V K) :
    C *ᵥ x ∈ coordinateOrthogonal (pairRows η θ) := by
  rw [← Q.row_eq A small]
  apply kill_row
  intro v
  rw [mulVec_mulVec,← gammaOut_mul a, beta_realize]
  change gammaOut a (a.toCoefficients.alpha C * (words a η v * y)) *ᵥ x = 0
  rw [mul_left_comm,dead,mul_zero,map_zero,zero_mulVec]

end Incidence

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Incidence.dead_columns
