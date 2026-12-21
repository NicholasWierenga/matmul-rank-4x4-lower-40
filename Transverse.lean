module

public import ThreeMaps
public import InjectiveRow

@[expose] public section

/-! On an open set of centers the hyperplane contains a row
where evaluation of the three full maps is injective. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}
open DefectRatio


omit [Fintype I] in
theorem transverse_open (D : Submodule K (Maps K))
    (good : ∃ u, Function.Injective (rowRead D u)) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧
      ∀ f ∈ T, ∃ u, f ⬝ᵥ u = 0 ∧ Function.Injective (rowRead D u) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨u,hu⟩ := good
  obtain ⟨f,fn,fu,_⟩ := Transfer.center_pair u u
  obtain ⟨r,rf⟩ := exists_dotProduct_eq_one _ fn
  let U := (rowProject r).flip u
  let F := (rowRead D).comp U
  have eq : U f = u := by
    change (r ⬝ᵥ f) • u - (f ⬝ᵥ u) • r = u
    rw [rf,fu,one_smul,zero_smul,sub_zero]
  have inj : Function.Injective (F f) := by
    change Function.Injective (rowRead D (U f))
    rw [eq]
    exact hu
  refine ⟨_,kernel_open (K:=K) (X:=D) (Y:=V K) F 0,⟨f,?_⟩,?_⟩
  · change finrank K (F f).ker ≤ 0
    rw [LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  intro g hg
  refine ⟨U g,?_,LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (Nat.eq_zero_of_le_zero hg))⟩
  change g ⬝ᵥ ((r ⬝ᵥ g) • u - (g ⬝ᵥ u) • r) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm g r,mul_comm,sub_self]

theorem Setting.transverse [IsAlgClosed K] (A : Setting a η S v)
    (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      (∀ f ∈ T, finrank K ((fullMaps a η).map (restrict f)) = 3) ∧
      ∀ f ∈ T, ∃ u, f ⬝ᵥ u = 0 ∧ Function.Injective (rowRead (fullMaps a η) u) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K D = 3 := A.three hr one
  have cap (u : V K) (un : u ≠ 0) : finrank K (rowRead D u).ker ≤ 1 := by
    have eq := (rowRead D u).finrank_range_add_finrank_ker
    have low : 2 ≤ finrank K (rowRead D u).range := two_at A un
    rw [dim] at eq
    omega
  obtain ⟨T,op,ne,le,full⟩ := A.preserve (show fullMaps a η ≤ D from le_rfl) (dim.le.trans (by decide : (3:ℕ) ≤ 4))
  obtain ⟨U,ou,nu,hit⟩ := transverse_open D (injective_row dim cap)
  exact ⟨T ∩ U,op.inter ou,meet_open _ _ op ou ne nu,
    fun _ h => le h.1,fun f h => (full f h.1).trans dim,fun f h => hit f h.2⟩

end
end High39.Last
