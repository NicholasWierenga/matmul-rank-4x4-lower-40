module

public import FourGrowth334
public import MMRank.PointTestRecalibration

@[expose] public section

/-! Any 26-product formula for (3,3,4) over an algebraically closed
field has at least four disjoint three-label atoms. No genericity or
normalization hypotheses remain in this statement. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I)

theorem nonzero (hr : Fintype.card I = 26) : a.toCoefficients.NonzeroTerms := by
  classical
  intro i
  by_contra hn
  let c : Alg K {j : I // j ≠ i} := {
    U := fun j => a.U j
    V := fun j => a.V j
    W := fun j => a.W j
    exact_formula := by
      intro A B
      rw [a.exact_formula A B]
      apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
      intro j hj
      have he : j = i := by simpa using hj
      subst j
      simp only [not_and_or, ne_eq, not_not] at hn
      rcases hn with hu | hv | hw
      · simp [hu]
      · simp [hv]
      · simp [hw] }
  have hb := lower334 c
  have hc := Fintype.card_subtype_lt (p := fun j : I => j ≠ i) (x := i) (by simp)
  omega

theorem live (η : P K) (w : Window a η) : Live a η := by
  intro i
  by_contra! h
  let L := Submodule.span K {η}
  have sub : (a.V i).mulVecLin.range ≤ L := by
    rintro _ ⟨x,rfl⟩
    change a.V i *ᵥ x ∈ Submodule.span K {η}
    rw [← orthogonal_span η w.nonzero]
    intro g hg
    have hb : a.toCoefficients.beta (vecMulVec x g) ∈ restB a η := by
      refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
      rintro _ ⟨v,rfl⟩
      rw [Matrix.vecMulLinear_apply,vecMul_vecMulVec]
      exact Submodule.smul_mem _ _ hg
    have z := h _ hb
    change trace (a.V i * vecMulVec x g) = 0 at z
    rw [mul_vecMulVec,trace_vecMulVec] at z
    exact (dotProduct_comm _ _).trans z
  have bad : η ∉ (a.V i).mulVecLin.range := by
    intro hi
    have d := Submodule.finrank_mono sub
    rw [LinearMap.range_eq_top.mpr (w.regular i hi),finrank_top,
      show finrank K L = 1 from finrank_span_singleton w.nonzero,
      show finrank K (Fin 3 → K) = 3 by simp] at d
    omega
  have vanish (x : S K) : a.V i *ᵥ x = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (sub ⟨x,rfl⟩)
    by_cases z : c = 0
    · exact hc.symm.trans (by rw [z,zero_smul])
    exact (bad ((Submodule.smul_mem_iff _ z).mp (by rw [hc];exact ⟨x,rfl⟩))).elim
  apply (nonzero a w.length i).2.1
  ext j k
  simpa using congrFun (vanish (Pi.single k 1)) j

def unscale (u : I → Kˣ) (t : (a.rescale u).PhysicalAtom) : a.PhysicalAtom where
  first := t.first
  last := t.last
  first_ne_zero := t.first_ne_zero
  last_ne_zero := t.last_ne_zero
  card_support := by rw [← a.gamma_rescale_support u];exact t.card_support

theorem unscale_support (u : I → Kˣ) (t : (a.rescale u).PhysicalAtom) :
    (unscale a u t).support = t.support := (a.gamma_rescale_support u t.test).symm

theorem four_atoms [IsAlgClosed K] (hr : Fintype.card I = 26) :
    ∃ t : Fin 4 → a.PhysicalAtom, Function.Injective (fun j => (t j).support) ∧
      Pairwise (fun j k => Disjoint (t j).support (t k).support) := by
  obtain ⟨η,u,w⟩ := window a hr (nonzero a hr)
  obtain ⟨t,ht⟩ := atom_floor (a.rescale u) η w (live _ _ w)
  let s := fun j => unscale a u (t j)
  have hs : Function.Injective (fun j => (s j).support) := by
    intro j k h
    apply ht
    exact (unscale_support a u (t j)).symm.trans (h.trans (unscale_support a u (t k)))
  exact ⟨s,hs,ExactAlgorithm.PhysicalAtom.pairwise_disjoint_support s hs⟩

end
end Rank334

#print axioms Rank334.four_atoms
