module

public import EqualityDefect
public import MultiplicationDefect
public import ProjectedCost

@[expose] public section

/-! The induced defect rank constraints on actual initial and
second spaces. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


theorem product_cap (hn : η ≠ 0) (J : Chart K)
    (T : Submodule K (QuotB a η)) (all : ∀ v : V K, ((defect a η).flip v).range ≤ T) :
    finrank K (M3 a η J * B0 a η) ≤ 12 + finrank K T := by
  let L := M3 a η J * B0 a η
  let q := (B0 a η).mkQ.domRestrict L
  have le : L ≤ T.comap (B0 a η).mkQ := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ y hy
    exact all (u ᵥ* J) ⟨⟨y,hy⟩,rfl⟩
  have range : q.range ≤ T := by rintro _ ⟨x,rfl⟩;exact le x.property
  have sub : q.ker.map L.subtype ≤ B0 a η := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
  have cap := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,b_dim a η hn] at cap
  have hi := Submodule.finrank_mono range
  have sz := q.finrank_range_add_finrank_ker
  exact (sz.symm.le.trans (Nat.add_le_add hi cap)).trans_eq (Nat.add_comm _ _)

theorem normalized_budget [Infinite K]
    (hn : η ≠ 0) (S : Set (V K)) (line : OpenLine K S)
    (n : ℕ) (dim : ∀ f ∈ S, finrank K (atZ a η f) = n) (f : V K) (hf : f ∈ S)
    (r : V K) (one : words a η r = 1) (orth : r ⬝ᵥ f = 0) :
    3*n ≤ 12 + 2*finrank K (fullZ a η) ∧
    (3*n = 12 + 2*finrank K (fullZ a η) →
      ∀ J : Chart K, finrank K (M3 a η J * B0 a η) + finrank K (fullZ a η) ≤ 12+n) := by
  let _ : Nonempty I := by
    by_contra no
    let _ : IsEmpty I := not_nonempty_iff.mp no
    have n := words_injective a η hn
    obtain ⟨u,un⟩ := exists_ne (0 : V K)
    exact un (n (Subsingleton.elim _ _))
  have rn : r ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at one;exact one)
  let P := coordinateHyperplane r
  have dp : finrank K P = 3 := by
    have h : finrank K P+1 = 4 := hyper_dim _ rn
    omega
  have live : (S ∩ (P : Set (V K))).Nonempty := ⟨f,hf,orth⟩
  let Q := defect a η
  have size (x : V K) (hx : x ∈ S ∩ (P : Set (V K))) : finrank K (fibre Q x) = n :=
    (fibre_dim a η r one x ((dotProduct_comm _ _).trans hx.2)).trans (dim x hx.1)
  have low := triple_lower Q _ n size (covers_slice S line P dp live) ⊤ (fun _ _ => le_top)
  rw [finrank_top,b_dim a η hn,show finrank K Q.ker = _ from core_dim a η hn r one] at low
  refine ⟨low,?_⟩
  intro eq J
  obtain ⟨u,hu,all⟩ := triple_equality Q S line P dp live n size
    (by rw [b_dim a η hn,show finrank K Q.ker = _ from core_dim a η hn r one];exact eq)
  rw [show finrank K Q.ker = _ from core_dim a η hn r one] at hu
  have upper := product_cap a η hn J _ all
  change finrank K (M3 a η J * B0 a η) ≤ 12 + finrank K (Q.flip u).range at upper
  omega

end
end Moving39
