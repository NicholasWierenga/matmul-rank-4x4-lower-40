module

public import Bound334
public import LargeZ

@[expose] public section

/-! At length 26 in format (3,3,4), the second conductor has dimension
at most four. The three-dimensional column side changes the capacity
and growth compared to the analogous RectTop estimate for (3,4,4). -/
namespace Rank334
open Matrix Module MMRank Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

abbrev P (K : Type*) := Fin 3 → K
abbrev S (K : Type*) := Fin 4 → K
variable (a : Alg K I) (η : P K)

abbrev restB := a.toCoefficients.betaInto (coordinateHyperplane η)

structure Normal : Prop where
  nonzero : η ≠ 0
  gen : MatrixColumnGeneric a.U η
  one : (1 : I → K) ∈ M a η
  nz : ∀ m ∈ M a η, ∀ y ∈ restB a η, m*y = 0 → m = 0 ∨ y = 0

theorem dimF (hη : η ≠ 0) : finrank K (coordinateHyperplane η) = 2 := by
  have h := finrank_coordinateHyperplane_add_one η hη
  rw [Fintype.card_fin] at h
  omega

theorem sizeM (hη : η ≠ 0) : finrank K (M a η) = 3 := by
  rw [M,a.finrank_alphaOn,dimF η hη,Fintype.card_fin]

def smallRows (L : Submodule K (S K)) :
    Submodule K (S K →ₗ[K] coordinateHyperplane η) :=
  ⨅ v : L, (LinearMap.applyₗ v.val).ker

theorem smallRows_dim (hη : η ≠ 0) (L : Submodule K (S K)) :
    finrank K (smallRows η L) ≤ (4-finrank K L)*2 := by
  let W := smallRows η L
  let _ : AddCommGroup W := Submodule.addCommGroup (R := K)
    (M := S K →ₗ[K] coordinateHyperplane η) W
  have kill (T : W) : L ≤ T.val.ker :=
    fun v hv => (Submodule.mem_iInf _).mp T.property ⟨v,hv⟩
  have cap := finrank_le_annihilator_capacity (K := K) (V := S K)
    (W := ↥(coordinateHyperplane η)) (Z := ↥W)
    L ⊤ W.subtype W.subtype_injective (fun _ => le_top) kill
  rw [finrank_top,dimF η hη,show finrank K (S K) = 4 by simp [S]] at cap
  exact cap


def Y (d : Rank344.D a η) : P K →ₗ[K] P K →ₗ[K] S K :=
  rowLinearEquiv.toLinearMap.comp
    ((a.conductorMatrix (coordinateHyperplane η) d).comp (hyperplaneInput η))

theorem Y_sym (hη : η ≠ 0) (d : D a η) (u v : P K) :
    Y a η d u v = Y a η d v u := by
  change rowLinearEquiv (a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η u)) v =
    rowLinearEquiv (a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η v)) u
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply]
  exact a.conductorMatrix_hyperplane_reciprocity η hη d u v

theorem Y_span (hη : η ≠ 0) :
    Rank344.H a η = Submodule.span K (Set.range fun p : D a η × P K => Y a η p.1 p.2) := by
  unfold Rank344.H Phys
  rw [a.conductorPhysicalSpace_eq_span_hyperplane η hη,Submodule.map_span,← Set.range_comp]
  rfl

theorem Y_mem (hη : η ≠ 0) (d : D a η) (u : P K) :
    Y a η d u ∈ Rank344.H a η := by
  rw [Y_span a η hη]
  exact Submodule.subset_span ⟨(d,u),rfl⟩

theorem generated (hη : η ≠ 0) (hn : 1 ≤ finrank K (E a η)) :
    ∃ d, Y a η d ≠ 0 := by
  by_contra! h
  have hz : Rank344.H a η ≤ ⊥ := by
    rw [Y_span a η hη]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨d,u⟩,rfl⟩
    exact DFunLike.congr_fun (h d) u
  rw [← Rank344.dim_H,le_bot_iff.mp hz,finrank_bot] at hn
  omega

theorem fixed_cap (n : Normal a η) (L : Submodule K (S K)) (hl : finrank K L = 1)
    (fixed : ∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u) :
    finrank K (M a η * Z a η) ≤ 6 := by
  let S := smallRows η L
  have sub : M a η * Z a η ≤ S.map (a.betaOnLinearInto (coordinateHyperplane η)) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨A,hA,rfl⟩ z hz
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η n.nonzero ⟨A,hA⟩
    let t : Z a η := ⟨z,hz⟩
    rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    refine ⟨a.secondConductorIntoFamily η t u,?_,a.betaOnLinearInto_secondConductor η t u⟩
    change a.secondConductorIntoFamily η t u ∈ smallRows η L
    rw [smallRows,Submodule.mem_iInf]
    intro v
    exact mem_blocked.mp (fixed u v.property) t
  have upper := (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ _).trans (smallRows_dim η n.nonzero L))
  rwa [hl] at upper

theorem second_lower (n : Normal a η) (hz : 1 ≤ finrank K (Z a η)) :
    finrank K (Z a η) + 2 ≤ finrank K (M a η * Z a η) := by
  have g := saturated_growth_of_noZeroDivisors _ _ n.one
    (Submodule.one_le_finrank_iff.mp hz) n.nz
  rw [sizeM a η n.nonzero] at g
  change 3 + finrank K (Z a η) ≤ finrank K (M a η * Z a η) + 1 at g
  omega


variable [IsAlgClosed K]

theorem rect_fixed (he : 2 ≤ finrank K (E a η)) (n : Normal a η)
    (cap : ∀ u : P K, u ≠ 0 → finrank K (blocked (a.secondConductorIntoFamily η) u) ≤ 1) :
    ∃ L : Submodule K (S K), finrank K L = 1 ∧ ∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u := by
  by_contra! none
  have free : ∀ L : Submodule K (S K), finrank K L = 1 →
      ¬∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u := by
    intro L hl h
    obtain ⟨u,hu⟩ := none L hl
    exact hu (h u)
  obtain ⟨d,hd⟩ := generated a η n.nonzero (by omega)
  obtain ⟨x,y,hx,hy,hz⟩ := Rank38.has_singular _ hd (Y_sym _ _ n.nonzero d)
  let X := Y a η d x
  have hm : X ∈ Rank344.H a η := Y_mem _ _ n.nonzero _ _
  have hj := H_sym a η n.nonzero
  have rank : finrank K X.range = 1 := (singular_line cap (hj hm) hx hy hz).2
  have dim : finrank K (P K) = 3 := by simp [P]
  have ln := Projection44.one_singular_line dim _ cap free _ hj X hm rank
  have sub : Rank344.H a η ≤ Submodule.span K {X} := by
    rw [Y_span _ _ n.nonzero]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,u⟩,rfl⟩
    have sym := Y_sym a η n.nonzero w
    obtain ⟨p,q,hp,hq,hzero⟩ := Rank38.symmetric_zero _ sym
    have mem := ln _ (Y_mem a η n.nonzero w p) q hq hzero
    exact Projection44.crosses_line dim _ X hx rank ln _ (Y_mem a η n.nonzero w) sym p hp mem u
  have small := Submodule.finrank_mono sub
  rw [Rank344.dim_H,finrank_span_singleton (show X ≠ 0 from hx)] at small
  omega


omit [IsAlgClosed K] in
theorem high_cap (n : Normal a η) (hz : 5 ≤ finrank K (Z a η)) :
    ∀ u : P K, u ≠ 0 → finrank K (blocked (a.secondConductorIntoFamily η) u) ≤ 1 := by
  have hf := dimF η n.nonzero
  have hs : finrank K (S K) = 4 := by simp [S]
  let B := a.secondConductorIntoFamily η
  have hn := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  have cap (u : Fin 3 → K) (hu0 : u ≠ 0) : finrank K (blocked B u) ≤ 1 := by
    have hi : Function.Injective (B.flip u) := by
      intro z z' heq
      apply sub_eq_zero.mp
      have hz' : B.flip u (z-z') = 0 := by rw [map_sub, heq, sub_self]
      exact (hn (z-z') u hz').resolve_right hu0
    have he := finrank_le_annihilator_capacity (blocked B u) ⊤ (B.flip u) hi
      (fun _ => le_top) (fun z _ h => mem_blocked.mp h z)
    rw [finrank_top, hf, hs] at he
    change finrank K (Z a η) ≤ _ at he
    omega
  exact cap

theorem sharpened (hr : Fintype.card I = 26) (n : Normal a η) :
    8 ≤ finrank K (D a η) + finrank K (Z a η) ∧
    finrank K (Z a η) ≤ 4 ∧ 4 ≤ finrank K (D a η) ∧
    finrank K (D a η) ≤ finrank K (E a η) ∧ finrank K (E a η) ≤ 7 := by
  obtain ⟨dz,zb,eb,de,_⟩ := basic_bounds a η n.nonzero n.one n.nz (by omega)
  have low : finrank K (Z a η) ≤ 4 := by
    by_contra! high
    obtain ⟨L,hl,hf⟩ := rect_fixed a η (by omega) n (high_cap a η n high)
    have upper := fixed_cap a η n L hl hf
    have lower := second_lower a η n (by omega)
    omega
  omega

end
end Rank334

#print axioms Rank334.sharpened
