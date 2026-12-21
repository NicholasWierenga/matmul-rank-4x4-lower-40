module

public import Six334

@[expose] public section

/-! Every nonzero vector is orthogonal to at most three of the
last directions. This assertion is independent of normalization. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Alg K I} (s : Six a)

namespace Six

def scaled (u : I → Kˣ) : Six (a.rescale u) where
  t j := (s.t j).rescale u
  inj := by
    intro i j h
    apply s.inj
    exact (a.gamma_rescale_support u (s.t i).test).symm.trans
      (h.trans (a.gamma_rescale_support u (s.t j).test))

variable (η : P K) (w : Window a η) (L : PencilSpace K) (eq : compatible a η = L.space)
include w eq

theorem through (i : J) :
    ∃ D ∈ L.space, D ≠ 0 ∧ D.range = (dotProductBilin K K (s.b i)).ker ∧
      coordinateOrthogonal D.range = Submodule.span K {s.b i} := by
  let _ : AddCommGroup L.space := Submodule.addCommGroup (R := K) (M := Col K) _
  obtain ⟨v,hv⟩ := first_onto a (s.t i)
  let T : L.space →ₗ[K] K := (dotProductBilin K K (s.b i)).comp
    ((LinearMap.applyₗ v).comp L.space.subtype)
  have kn : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self,L.dim];omega)
  obtain ⟨D,hd,ne⟩ := T.ker.ne_bot_iff.mp kn
  have dn : D.val ≠ 0 := fun e => ne (Subtype.ext e)
  have zero : s.b i ⬝ᵥ D.val v = 0 := hd
  have all (u) : s.b i ⬝ᵥ D.val u = 0 := by
    have h := atom_eval a η w (s.t i) D.val (eq.ge D.property) v u
    rw [hv,one_mul,show (s.t i).last ⬝ᵥ D.val v = 0 from zero,mul_zero] at h
    exact h
  have dr : finrank K D.val.range = 3 :=
    (LinearMap.finrank_range_of_inj (L.inj _ D.property dn)).trans (by simp [P])
  refine ⟨D.val,D.property,dn,?_,?_⟩
  · have sub : D.val.range ≤ (dotProductBilin K K (s.b i)).ker := by
      rintro _ ⟨u,rfl⟩
      exact all u
    apply Submodule.eq_of_le_of_finrank_le sub
    have nz : dotProductBilin K K (s.b i) ≠ 0 := by
      obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (s.bn i)
      intro e
      have z : s.b i ⬝ᵥ x = 0 := DFunLike.congr_fun e x
      rw [dotProduct_comm,hx] at z
      exact one_ne_zero z
    have d := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [show finrank K (S K) = 4 by simp [S]] at d
    rw [dr]
    exact Nat.le_of_succ_le_succ d.le
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    rintro _ ⟨x,rfl⟩
    exact (dotProduct_comm (D.val x) (s.b i)).trans (all x)
  rw [finrank_coordinateOrthogonal,dr,Fintype.card_fin,finrank_span_singleton (s.bn i)]

variable [IsAlgClosed K] (hr : Fintype.card I = 26)
include hr

theorem last_cap_at (y : S K) (yn : y ≠ 0) (T : Finset J)
    (kill : ∀ i ∈ T, s.b i ⬝ᵥ y = 0) : T.card ≤ 3 := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨D,hd,dn,r,o⟩ := s.through η w L eq i
  have hm : y ∈ D.range := by rw [r];exact kill _ hi
  obtain ⟨u,rfl⟩ := hm
  have un : u ≠ 0 := fun e => yn (by rw [e,map_zero])
  have cap : (T.erase i).card ≤ 2 := by
    apply s.first_cap hr η w L eq u un
    intro j hj
    obtain ⟨ne,hj'⟩ := Finset.mem_erase.mp hj
    by_contra bad
    apply s.distinct hr j i ne
    rw [← o]
    rintro _ ⟨v,rfl⟩
    have h := atom_eval a η w (s.t j) D (eq.ge hd) u v
    rw [show (s.t j).last ⬝ᵥ D u = 0 from kill j hj',mul_zero] at h
    exact (dotProduct_comm (D v) (s.b j)).trans ((mul_eq_zero.mp h).resolve_left bad)
  have e := Finset.card_erase_add_one hi
  omega

omit w eq in
theorem last_cap (y : S K) (yn : y ≠ 0) (T : Finset J)
    (kill : ∀ i ∈ T, s.b i ⬝ᵥ y = 0) : T.card ≤ 3 := by
  obtain ⟨M,h⟩ := only_two a hr
  obtain ⟨θ,u,W,_,e⟩ := h.exists
  exact (s.scaled u).last_cap_at θ W M e hr y yn T kill

end Six
end
end Rank334

#print axioms Rank334.Six.last_cap
