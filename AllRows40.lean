module

public import NoMovingRow40

@[expose] public section

/-! Any two centers with distinct defects have injective evaluation at every nonzero common row. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section DefectRatio
variable {D : Submodule K (Maps K)}

omit [Fintype I] in
theorem perpendicular_three (f g h : V K) :
    ∃ u : V K, u ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ g ⬝ᵥ u = 0 ∧ h ⬝ᵥ u = 0 := by
  let R : V K →ₗ[K] V K →ₗ[K] K := dotProductBilin K K
  let P := (R f).prod ((R g).prod (R h))
  have d := P.finrank_range_add_finrank_ker
  have full : finrank K (V K) = 4 := by simp [V]
  have small : finrank K P.range ≤ 3 := P.range.finrank_le.trans_eq (by
    rw [Module.finrank_prod,Module.finrank_prod,finrank_self])
  have nonzero : P.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp
    ((show ∀ x y z : ℕ, x+y=z → z=4 → x≤3 → 1≤y by omega) _ _ _ d full small)
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp nonzero
  exact ⟨u,un,congrArg Prod.fst (LinearMap.mem_ker.mp hu),
    congrArg (fun x => x.2.1) (LinearMap.mem_ker.mp hu),
    congrArg (fun x => x.2.2) (LinearMap.mem_ker.mp hu)⟩

namespace FixedJump
variable (A : FixedJump a η S v D)
include A

theorem dual_space (hf : f ∈ S) (fr : f ⬝ᵥ r = 0) :
    (rowQ a η f ⟨r,fr⟩).ker = coordinateOrthogonal (evalAt D r).range := by
  apply le_antisymm
  · intro b hb x hx
    obtain ⟨L,rfl⟩ := hx
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hb)
      ⟨_,(A.fields.fixed _ hf).le ⟨L.val,L.property,rfl⟩⟩
  intro b hb
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro F
  obtain ⟨L,hL,e⟩ := (A.fields.fixed f hf).ge F.property
  change F.val ⟨r,fr⟩ ⬝ᵥ b = 0
  rw [← e]
  exact hb _ ⟨⟨_,hL⟩,rfl⟩

variable [IsAlgClosed K]

theorem all_rows (hf : f ∈ S) (hg : g ∈ S)
    (diff : valueAt a η v f ≠ valueAt a η v g)
    (fr : f ⬝ᵥ r = 0) (gr : g ⬝ᵥ r = 0) (rn : r ≠ 0) :
    Function.Injective (evalAt D r) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra no
  have d := (evalAt D r).finrank_range_add_finrank_ker
  have nonzero : 1 ≤ finrank K (evalAt D r).ker :=
    Submodule.one_le_finrank_iff.mpr (fun h => no (LinearMap.ker_eq_bot.mp h))
  apply MovingRow.impossible (a:=a) (η:=η) (S:=S) (D:=D) (r:=r) (v:=v)
  refine ⟨A,rn,?_,A.spread hf hg fr gr diff⟩
  intro p hp pr
  rw [A.dual_space hp.1 pr,finrank_coordinateOrthogonal,Fintype.card_fin]
  exact (show ∀ x y z : ℕ, x+y=z → 1≤y → z=3 → 2≤4-x by omega) _ _ _ d nonzero A.fields.dim

theorem same_plane (hf : f ∈ S) (fr : f ⬝ᵥ r = 0) (rn : r ≠ 0)
    (drop : 2 ≤ finrank K (rowQ a η f ⟨r,fr⟩).ker) (hg : g ∈ atRow S r) :
    valueAt a η v f = valueAt a η v g := by
  by_contra ne
  have inj := A.all_rows hf hg.1 ne fr ((dotProduct_comm _ _).trans hg.2) rn
  rw [A.dual_space hf fr,finrank_coordinateOrthogonal,Fintype.card_fin,
    LinearMap.finrank_range_of_inj inj,A.fields.dim] at drop
  contradiction

theorem two_values : ∃ f ∈ S, ∃ g ∈ S, valueAt a η v f ≠ valueAt a η v g := by
  obtain ⟨g,hg⟩ := A.jump.window.live
  have low := A.jump.band.values_dim _ hg
  obtain ⟨f,hf,diff⟩ := Band.strict_value (Q:=globalDefect a η) (v:=v) (S:=S)
    (valueAt a η v g) ((show finrank K (valueAt a η v g) < 2 from Nat.lt_succ_of_le low.le).trans_le
      (must_vary A.fields A.jump))
  exact ⟨f,hf,g,hg,fun h => diff h.le⟩

theorem high_rank (F : Maps K) (mem : F ∈ D) (low : finrank K F.range ≤ 1) : F = 0 := by
  obtain ⟨f,hf,g,hg,diff⟩ := A.two_values
  let T := (dotProductBilin K K f).prod ((dotProductBilin K K g).prod F.rangeRestrict)
  have full : finrank K (V K) = 4 := by simp [V]
  have small : finrank K T.range ≤ 3 := T.range.finrank_le.trans (by
    rw [Module.finrank_prod,Module.finrank_prod,finrank_self]
    omega)
  have nonzero : T.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp
    ((show ∀ x y z : ℕ, x+y=z → z=4 → x≤3 → 1≤y by omega) _ _ _ T.finrank_range_add_finrank_ker full small)
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp nonzero
  have e := LinearMap.mem_ker.mp hu
  have inj := A.all_rows hf hg diff (r:=u) (congrArg Prod.fst e) (congrArg (fun x => x.2.1) e) un
  have z : evalAt D u ⟨F,mem⟩ = 0 := congrArg (fun x => x.2.2.val) e
  exact congrArg Subtype.val (inj (z.trans (map_zero _).symm))

end FixedJump

end
end Length39.Four
