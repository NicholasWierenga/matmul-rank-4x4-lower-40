module

public import BlockBudget344
public import NoPure344

@[expose] public section

/-! At most twelve middle labels have columns in a plane. If
the remaining middle labels have rank one, the crossed rank sum
cannot reach 48. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

abbrev jointColumns (a : Rect K I) (G : Set I) :=
  ⨆ i : G, (a.V i.val).mulVecLin.range

def combinedGeneric (a : Rect K I) (η : V K) : Prop :=
  ∀ G, η ∈ jointColumns a G → jointColumns a G = ⊤

theorem combined_open (a : Rect K I) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧
      ∀ y, MvPolynomial.eval y g ≠ 0 → combinedGeneric a y := by
  obtain ⟨g,hg,good⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : M4 K)) (jointColumns a)
  refine ⟨g,hg,?_⟩
  intro y hy G mem
  apply top_unique
  intro v _
  have e := good y hy G () (by rw [one_mulVec];exact mem) v
  rwa [one_mulVec] at e

theorem joint_mem (G : Set I) (i : I) (hi : i ∈ G) :
    (a.V i).mulVecLin.range ≤ jointColumns a G :=
  le_iSup (fun j : G => (a.V j.val).mulVecLin.range) ⟨i,hi⟩

theorem column_pair (hr : Fintype.card I = 32) (G : Set I)
    (d : finrank K (jointColumns a G) = 2) : G.ncard ≤ 12 := by
  let c := a.rotate
  let L := jointColumns a G
  have cols (i : I) (hi : i ∈ G) : (c.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    exact joint_mem G i hi ⟨x,rfl⟩
  have h := c.reflect.exterior_pair_budget L G cols
  rw [← (c.supportedTestsRadicalEquiv L G cols).finrank_eq,d,Fintype.card_fin] at h
  obtain ⟨r,⟨b⟩,eq⟩ := c.reflect.exists_rectangular_compression L G cols
  have quotient : finrank K ((Fin 4 → K) ⧸ L) = 2 := by
    rw [Submodule.finrank_quotient,d,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have low : 20 ≤ r :=
    (show ∀ b : ExactAlgorithm K (Fin 4) (Fin (finrank K ((Fin 4 → K) ⧸ L))) (Fin 3) (Fin r),
      20 ≤ r by rw [quotient];exact r423 r) b
  rw [← eq] at h
  have count := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at count
  have cap := c.supportedTests_capacity L G cols
  have dim := (c.toCoefficients.supportedTestImage G).finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  rw [d] at cap
  omega

theorem impossible_pair (hr : Fintype.card I = 32)
    (safe : combinedGeneric a η) (t : coordinateHyperplane η) (tn : t.val ≠ 0)
    (alt : ∀ i, t.val ᵥ* a.V i = 0 ∨ (a.V i).rank ≤ 1) : False := by
  let G := {i | t.val ᵥ* a.V i = 0}
  let L := jointColumns a G
  have sub : L ≤ coordinateHyperplane t.val := by
    apply iSup_le
    intro i
    rintro _ ⟨x,rfl⟩
    change t.val ⬝ᵥ (a.V i.val *ᵥ x) = 0
    rw [dotProduct_mulVec,i.property,zero_dotProduct]
  have dim := hyper_dim t.val tn
  have out : η ∉ L := by
    intro h
    have eq : L = ⊤ := safe G h
    have lo := Submodule.finrank_mono sub
    rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at lo
    omega
  have le : L ⊔ Submodule.span K {η} ≤ coordinateHyperplane t.val := by
    apply sup_le sub
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change t.val ⬝ᵥ η = 0
    rw [dotProduct_comm]
    exact t.property
  have d := Submodule.finrank_mono le
  rw [Submodule.finrank_sup_span_singleton out] at d
  have inside (i : I) (hi : i ∈ G) : (a.V i).rank ≤ finrank K L :=
    Submodule.finrank_mono (joint_mem G i hi)
  have cost := Rank334.cross_sum a.rotate
  have total : 48 ≤ ∑ i, (a.V i).rank := cost
  have outside (i : I) (hi : i ∉ G) : (a.V i).rank ≤ 1 := (alt i).resolve_left hi
  have two : finrank K L = 2 := by
    by_contra e
    have dl : finrank K L ≤ 2 := Nat.le_of_succ_le_succ
      (d.trans (Nat.le_of_succ_le_succ dim.le))
    have h1 : finrank K L ≤ 1 := Nat.le_of_lt_succ (lt_of_le_of_ne dl e)
    have bound (i : I) : (a.V i).rank ≤ 1 := by
      by_cases h : i ∈ G
      · exact (inside i h).trans h1
      exact outside i h
    have bad := total.trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i))
    simp [hr] at bad
  have count := column_pair (a:=a) hr G two
  have bound (i : I) : (a.V i).rank ≤ 1 + (if i ∈ G then 1 else 0) := by
    by_cases h : i ∈ G
    · rw [ite_eq_left h]
      exact (inside i h).trans_eq two
    rw [ite_eq_right h,add_zero]
    exact outside i h
  have hi := total.trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i))
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at hi
  simp only [Finset.sum_const,Finset.card_univ,hr,smul_eq_mul,mul_one] at hi
  have eq : Finset.univ.filter (fun i => i ∈ G) = G.toFinset := by ext;simp
  rw [eq,Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
  omega

end
end Rect33.Low

#print axioms Rect33.Low.impossible_pair

