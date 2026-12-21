module

public import PencilLine

@[expose] public section

/-! Necessary conditions for variable second conductors whose
dimension exceeds the full conductor dimension by one. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last
variable {v : V K}


structure Jump (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) (v : V K) : Prop where
  window : Window a η S n
  core : finrank K (fullZ a η) + 1 = n
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0

theorem make_jump (G : Window a η S n) (core : finrank K (fullZ a η) + 1 = n) :
    ∃ T v, Jump a η T n v := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (G.center f hf).1
  let T := S ∩ {x | x ∉ coordinateHyperplane v}
  have ht : f ∈ T := ⟨hf,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
  exact ⟨T,v,⟨G.prep,G.line.inter (outside_open _),⟨f,ht⟩,
    fun g hg => G.center _ hg.1,fun g hg => G.dim _ hg.1⟩,core,
    fun x h e => h.2 ((dotProduct_comm v x).trans e)⟩


namespace Jump
variable (A : Jump a η S n v)
include A

theorem band : PencilLine (globalDefect a η) v S := by
  refine ⟨A.window.line,A.window.live,A.good,?_⟩
  intro f hf
  rw [global_fibre,A.window.dim _ hf,global_ker A.window.prep.hη,A.core]

theorem dm : finrank K (Rank344.M a η) = 4 := by
  rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
    Nat.add_right_cancel (hyper_dim _ A.window.prep.hη),Fintype.card_fin]

theorem prod_le : Rank344.M a η * pool a η S ≤ lifted a η S v := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨B,hB,rfl⟩ y hy
  obtain ⟨w,hw⟩ := hyperplaneInput_surjective η A.window.prep.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η w).val = B from congrArg Subtype.val hw]
  change globalDefect a η y w ∈ defects a η S v
  have work : pool a η S ≤ (defects a η S v).comap ((globalDefect a η).flip w) := by
    apply iSup_le
    intro g z hz
    change globalDefect a η z w ∈ defects a η S v
    rw [fibre_value (globalDefect a η) g.val z hz v (A.good _ g.property) w]
    exact Submodule.smul_mem _ _ ⟨z,fibre_in _ _ g.property hz,rfl⟩
  exact work hy

theorem upper : finrank K (lifted a η S v) ≤ 12 + finrank K (defects a η S v) :=
  extend_upper A.window.prep.hη _

theorem pool_le : pool a η S ≤ lifted a η S v :=
  (le_mul_of_one_mem _ _ A.window.prep.h1).trans A.prod_le

theorem pool_cap : finrank K (pool a η S) ≤ 12 + finrank K (defects a η S v) :=
  (Submodule.finrank_mono A.pool_le).trans A.upper

theorem positive : 1 ≤ finrank K (defects a η S v) := by
  obtain ⟨f,hf⟩ := A.window.live
  exact (A.band.values_dim f hf).ge.trans (Submodule.finrank_mono (in_values hf))

variable [Infinite K]


theorem four (lo : 6 ≤ n) : finrank K (defects a η S v) ≤ 4 := by
  have core := A.core
  exact A.band.four (by rw [global_ker A.window.prep.hη];omega) A.pool_cap

theorem lower (b : ℕ) (lb : 2 ≤ b) (ub : b ≤ 3) (big : b ≤ finrank K (defects a η S v)) :
    n + 2 + b + finrank K (defects a η S v) ≤ finrank K (pool a η S) := by
  have h := A.band.lower b lb ub big
  rw [← A.core]
  rw [global_ker A.window.prep.hη] at h
  exact h

theorem not_two (lo : 6 ≤ n) (two : finrank K (defects a η S v) = 2) : False := by
  let M := Rank344.M a η
  let N := lifted a η S v
  let D := conductor N M
  have low : n + 2 + 2 + finrank K (defects a η S v) ≤ finrank K (pool a η S) :=
    A.lower 2 le_rfl (by decide) two.ge
  have sub : pool a η S ≤ D := fun x hx => mem_conductor.mpr
    (fun _ hm => A.prod_le (Submodule.mul_mem_mul hm hx))
  have big := low.trans (Submodule.finrank_mono sub)
  have cap : finrank K N ≤ 12 + finrank K (defects a η S v) := A.upper
  have near : finrank K N ≤ finrank K (B0 a η) + 2 := by
    rw [b_dim _ _ A.window.prep.hη];omega
  have tiny := short_of_near M N _ base_in near A.window.prep.hnz
  have bad : finrank K D ≤ 6 := small_conductor M N A.dm A.window.prep.h1 tiny (by
    change finrank K N ≤ finrank K D + 2;omega)
  omega

theorem near (lo : 6 ≤ n) (varies : finrank K (defects a η S v) ≠ 1) :
    n + 2 + 3 + finrank K (defects a η S v) ≤ finrank K (pool a η S) := by
  have pos := A.positive
  have two : finrank K (defects a η S v) ≠ 2 := A.not_two lo
  have h : 3 ≤ finrank K (defects a η S v) := by omega
  exact A.lower 3 (by decide) le_rfl h


end Jump
end
end Length39
