module

public import Position334
public import Graph334

@[expose] public section

/-! A six-atom family in each orientation supplies a cubic bipartite
graph. Every neighbor of an atom represents a different one of
its three labels, and all labels of that atom are accounted for. -/
namespace Rank334.Six
open MMRank Matrix Module Rank344
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} (s : Six a) (t : Six a.reflect)

theorem beta_test (k : J) (l : I) :
    a.toCoefficients.beta (vecMulVec (t.b k) (t.p k)) l =
    a.reflect.toCoefficients.gamma (t.t k).test l := by
  change trace (a.V l * vecMulVec (t.b k) (t.p k)) =
    trace ((a.V l).transpose * vecMulVec (t.p k) (t.b k))
  have e := trace_transpose_mul (a.V l) (vecMulVec (t.b k) (t.p k))
  rw [transpose_vecMulVec] at e
  exact e.symm

def rotated (k : J) : a.rotate.rotate.PhysicalAtom where
  first := t.b k
  last := t.p k
  first_ne_zero := t.bn k
  last_ne_zero := t.pn k
  card_support := by
    change {l | a.toCoefficients.beta (vecMulVec (t.b k) (t.p k)) l ≠ 0}.ncard = _
    simp_rw [beta_test t]
    exact (t.t k).card_support

theorem rotated_support (k : J) : (rotated t k).support = t.supp k := by
  ext l
  change a.toCoefficients.beta (vecMulVec (t.b k) (t.p k)) l ≠ 0 ↔ _
  rw [beta_test]
  rfl

def row (i : J) : Finset J := Finset.univ.filter (fun k => s.b i ⬝ᵥ t.b k ≠ 0)

theorem adj (i k : J) : k ∈ s.row t i ↔ s.b i ⬝ᵥ t.b k ≠ 0 := by simp [row]

theorem inc (i k : J) : k ∈ s.row t i ↔ i ∈ t.row s k := by
  rw [s.adj t i k,t.adj s k i,dotProduct_comm]
  exact Iff.rfl

theorem meet (i k : J) : k ∈ s.row t i ↔ (s.supp i ∩ t.supp k).Nonempty := by
  rw [adj,Set.inter_comm,← rotated_support t k]
  exact ((rotated t k).inter_nonempty_iff (s.t i)).symm

variable [IsAlgClosed K] (hr : Fintype.card I = 26)
include hr

theorem enumeration (i : J) :
    ∃ e : ↥(s.row t i) ≃ ↥(s.supp i), ∀ k, (e k).val ∈ t.supp k.val := by
  have rep (k : ↥(s.row t i)) : ∃ l : ↥(s.supp i), l.val ∈ t.supp k.val := by
    obtain ⟨l,hi,hk⟩ := (s.meet t i k.val).mp k.property
    exact ⟨⟨l,hi⟩,hk⟩
  choose e he using rep
  have inj : Function.Injective e := by
    intro k j eq
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (t.dis _ _ ne) (he k) (by rw [eq]; exact he j)
  have high := t.last_cap hr (s.b i) (s.bn i) (s.row t i)ᶜ (by
    intro k hm
    rw [dotProduct_comm]
    exact not_not.mp (fun h => Finset.mem_compl.mp hm ((s.adj t i k).mpr h)))
  have low := Fintype.card_le_of_injective e inj
  have d : Fintype.card ↥(s.supp i) = 3 := by rw [← Nat.card_eq_fintype_card];exact s.three i
  have eq : Fintype.card ↥(s.row t i) = Fintype.card ↥(s.supp i) := by
    rw [Finset.card_compl,show Fintype.card J = 6 from rfl] at high
    rw [Fintype.card_coe] at low ⊢
    omega
  exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨inj,eq⟩),he⟩

theorem row_size (i : J) : (s.row t i).card = 3 := by
  obtain ⟨e,_⟩ := s.enumeration t hr i
  rw [← Fintype.card_coe,Fintype.card_congr e,← Nat.card_eq_fintype_card]
  exact s.three i

theorem row_unique : Function.Injective (s.row t) := by
  intro i j eq
  by_contra ne
  let X := Submodule.span K {s.b i} ⊔ Submodule.span K {s.b j}
  have d : finrank K X = 2 := by
    unfold X
    rw [Submodule.finrank_sup_span_singleton (s.distinct hr j i (Ne.symm ne)),
      finrank_span_singleton (s.bn i)]
  have lo : finrank K (coordinateOrthogonal X) ≤ 2 := by
    rw [finrank_coordinateOrthogonal,d,Fintype.card_fin]
  have hi := t.plane hr _ lo (s.row t i)ᶜ (by
    intro k hk
    have hm : s.b i ⬝ᵥ t.b k = 0 := not_not.mp
      (fun h => Finset.mem_compl.mp hk ((s.adj t i k).mpr h))
    have hn : s.b j ⬝ᵥ t.b k = 0 := not_not.mp
      (fun h => Finset.mem_compl.mp hk (eq.ge ((s.adj t j k).mpr h)))
    change X ≤ ((dotProductBilin K K).flip (t.b k)).ker
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hn))
  rw [Graph.three_compl (s.row_size t hr i)] at hi
  omega

theorem graph : Graph.Cubic (s.row t) (t.row s) :=
  ⟨s.row_size t hr,t.row_size s hr,s.inc t,s.row_unique t hr,t.row_unique s hr⟩

end
end Rank334.Six

#print axioms Rank334.Six.graph
