module

public import Stationary334
public import Finite334

@[expose] public section

/-! Every length-26 algorithm has one fixed nonsingular pencil
realizing the compatible space on a dense set of normalizations.
There are only two possible second-conductor dimensions. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I)

def Level (k : ℕ) (η : P K) :=
  ∃ u : I → Kˣ, Window (a.rescale u) η ∧ finrank K (Z (a.rescale u) η) = k

def Chosen (L : PencilSpace K) (k : ℕ) (η : P K) :=
  ∃ u : I → Kˣ, Window (a.rescale u) η ∧ finrank K (Z (a.rescale u) η) = k ∧
    compatible (a.rescale u) η = L.space

variable [IsAlgClosed K]

theorem stationary (k : ℕ) (hk : k = 2 ∨ k = 3)
    (u s : I → Kˣ) (η θ : P K) (w : Window (a.rescale u) η) (W : Window (a.rescale s) θ)
    (hz : finrank K (Z (a.rescale u) η) = k) (z : finrank K (Z (a.rescale s) θ) = k) :
    compatible (a.rescale s) θ = compatible (a.rescale u) η := by
  rw [← rescale_between a u s] at W z ⊢
  rcases hk with rfl|rfl
  · exact fixed_two _ _ w hz _ _ W z
  exact fixed_three _ _ w hz _ _ W z

theorem two_dim (h : Dense (Level a 2)) (u : I → Kˣ) (η : P K)
    (w : Window (a.rescale u) η) (hz : finrank K (Z (a.rescale u) η) = 2) :
    finrank K (compatible (a.rescale u) η) = 2 := by
  have he := (six_eq _ _ w hz).2
  have low := family_cap _ _ w.toNormal
  have hi := compatible_dim _ _ w he
  by_contra bad
  let T := compatible (a.rescale u) η
  have ne : T ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by unfold T;omega)
  obtain ⟨D,hd,dn⟩ := T.ne_bot_iff.mp ne
  have inj := compatible_injective _ _ w he D hd dn
  obtain ⟨θ,⟨s,W,z⟩,reg⟩ := (h.and_open (regular_open a D)).exists
  have eq := stationary a 2 (Or.inl rfl) u s η θ w W hz z
  have small : finrank K (compatible (a.rescale s) θ) ≤ 1 := by rw [eq];omega
  exact no_saturated_fixed _ _ W D (eq.ge hd) inj (two_small _ _ W z small) reg

theorem pencil_of_dense (k : ℕ) (hk : k = 2 ∨ k = 3)
    (h : Dense (Level a k)) : ∃ L : PencilSpace K, Dense (Chosen a L k) := by
  obtain ⟨η,u,w,z⟩ := h.exists
  have dim : finrank K (compatible (a.rescale u) η) = 2 := by
    rcases hk with rfl|rfl
    · exact two_dim a h u η w z
    exact three_dim _ _ w z
  have inj : ∀ D ∈ compatible (a.rescale u) η, D ≠ 0 → Function.Injective D := by
    rcases hk with rfl|rfl
    · exact compatible_injective _ _ w (six_eq _ _ w z).2
    exact three_inj _ _ w z
  refine ⟨⟨_,dim,inj⟩,h.of_imp ?_⟩
  rintro θ ⟨s,W,Z'⟩
  exact ⟨s,W,Z',stationary a k hk u s η θ w W z Z'⟩

theorem pencil_cases (hr : Fintype.card I = 26) :
    (∃ L : PencilSpace K, Dense (Chosen a L 2)) ∨
    (∃ L : PencilSpace K, Dense (Chosen a L 3)) := by
  have h : Dense (fun η => Level a 2 η ∨ Level a 3 η) := by
    apply (dense_three a hr).of_imp
    rintro η ⟨u,w,z⟩
    have lo := w.zlow
    by_cases e : finrank K (Z (a.rescale u) η) = 2
    · exact Or.inl ⟨u,w,e⟩
    exact Or.inr ⟨u,w,by omega⟩
  exact h.cases.imp (pencil_of_dense a 2 (Or.inl rfl)) (pencil_of_dense a 3 (Or.inr rfl))

end
end Rank334

#print axioms Rank334.pencil_cases
