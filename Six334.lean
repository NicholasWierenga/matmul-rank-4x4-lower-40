module

public import Twice334

@[expose] public section

/-! For six distinct atoms, each last plane contains at most two
directions. A first hyperplane can kill at most two first directions
since evaluation on the fixed pencil is injective. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

abbrev J := Fin 6

structure Six (a : Alg K I) where
  t : J → a.PhysicalAtom
  inj : Function.Injective (fun j => (t j).support)

namespace Six
variable {a : Alg K I} (s : Six a)
def b (j : J) : S K := (s.t j).last
def p (j : J) : P K := (s.t j).first
def supp (j : J) := (s.t j).support
theorem bn (j : J) : s.b j ≠ 0 := (s.t j).last_ne_zero
theorem pn (j : J) : s.p j ≠ 0 := (s.t j).first_ne_zero
theorem three (j : J) : (s.supp j).ncard = 3 := (s.t j).card_support
theorem dis (i j : J) (ne : i ≠ j) : Disjoint (s.supp i) (s.supp j) :=
  ExactAlgorithm.PhysicalAtom.pairwise_disjoint_support s.t s.inj ne

variable [IsAlgClosed K] (hr : Fintype.card I = 26)
include hr

theorem plane (L : Submodule K (S K)) (lo : finrank K L ≤ 2)
    (T : Finset J) (sub : ∀ i ∈ T, s.b i ∈ L) : T.card ≤ 2 := by
  by_contra! big
  have low : Fintype.card (Fin 3) ≤ Fintype.card T := by simp; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le low
  let r := fun j => s.t (f j).val
  have inj : Function.Injective (fun j => (r j).support) :=
    s.inj.comp (Subtype.val_injective.comp f.injective)
  have mem (j) : (r j).last ∈ L := sub _ (f j).property
  by_cases two : finrank K L = 2
  · exact no_row_plane a hr r inj L two mem
  have nz : L ≠ ⊥ := fun h => (r 0).last_ne_zero (show (r 0).last ∈ (⊥ : Submodule K (S K))
    from h ▸ mem 0)
  have high : finrank K L < finrank K (S K) := lo.trans_lt (by simp [S])
  obtain ⟨x,hout⟩ := L.exists_of_finrank_lt high
  have out : x ∉ L := by simpa using hout 1 one_ne_zero
  have one := Submodule.one_le_finrank_iff.mpr nz
  exact no_row_plane a hr r inj (L ⊔ Submodule.span K {x}) (by
    rw [Submodule.finrank_sup_span_singleton out]; omega) (fun j => Submodule.mem_sup_left (mem j))

theorem distinct (i j : J) (ne : i ≠ j) : s.b i ∉ Submodule.span K {s.b j} := by
  intro h
  obtain ⟨k,hk⟩ : ∃ k : J, k ∉ ({i,j} : Finset J) := by
    by_contra! all
    have eq : ({i,j} : Finset J) = Finset.univ := Finset.eq_univ_iff_forall.mpr all
    have z := congrArg Finset.card eq
    simp [ne,J] at z
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  let L := Submodule.span K {s.b j} ⊔ Submodule.span K {s.b k}
  have lo : finrank K L ≤ 2 := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {s.b j}) (Submodule.span K {s.b k})
    rw [finrank_span_singleton (s.bn j),finrank_span_singleton (s.bn k)] at d
    unfold L
    omega
  have d := s.plane hr L lo {k,i,j} (by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left h
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  simp [hk.1,hk.2,ne] at d

variable (η : P K) (w : Window a η) (L : PencilSpace K) (eq : compatible a η = L.space)
include w eq

theorem first_cap (u : P K) (un : u ≠ 0) (T : Finset J)
    (sub : ∀ i ∈ T, firstAt a (s.t i) u = 0) : T.card ≤ 2 := by
  let _ : AddCommGroup L.space := Submodule.addCommGroup (R := K) (M := Col K) _
  let V : L.space →ₗ[K] S K := (LinearMap.applyₗ u).comp L.space.subtype
  have vi : Function.Injective V := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro D h
    by_contra n
    have dn : D.val ≠ 0 := fun e => n (Subtype.ext e)
    exact un (L.inj D.val D.property dn ((show D.val u = 0 from h).trans (map_zero _).symm))
  apply s.plane hr (coordinateOrthogonal V.range) (by
    rw [finrank_coordinateOrthogonal,LinearMap.finrank_range_of_inj vi,L.dim,Fintype.card_fin])
  intro i hi
  rintro _ ⟨D,rfl⟩
  obtain ⟨v,hv⟩ := first_onto a (s.t i)
  have h := atom_eval a η w (s.t i) D.val (eq.ge D.property) u v
  rw [sub _ hi,hv,zero_mul,one_mul] at h
  exact (dotProduct_comm (D.val u) (s.b i)).trans h.symm

end Six
end
end Rank334

#print axioms Rank334.Six.first_cap
