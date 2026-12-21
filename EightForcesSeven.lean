module

public import AfterSeven

@[expose] public section

/-! Equality in the defect count at projected dimension eight
would confine all products of the four-dimensional space with
the twelve-dimensional code to fourteen dimensions. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev allProducts (a : Square K I) (η : V K) := Rank344.M a η * B0 a η

theorem full_product_cap (hn : η ≠ 0)
    (T : Submodule K (QuotB a η)) (all : ∀ v : V K, ((defect a η).flip v).range ≤ T) :
    finrank K (allProducts a η) ≤ 12 + finrank K T := by
  let L := allProducts a η
  let q := (B0 a η).mkQ.domRestrict L
  have le : L ≤ T.comap (B0 a η).mkQ := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨A,hA,rfl⟩ y hy
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have hval : (hyperplaneInput η u).val = A := congrArg Subtype.val hu
    rw [← hval]
    exact all u ⟨⟨y,hy⟩,rfl⟩
  have range : q.range ≤ T := by rintro _ ⟨x,rfl⟩;exact le x.property
  have sub : q.ker.map L.subtype ≤ B0 a η := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
  have cap := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,b_dim a η hn] at cap
  have hi := Submodule.finrank_mono range
  have sz := q.finrank_range_add_finrank_ker
  exact (sz.symm.le.trans (Nat.add_le_add hi cap)).trans_eq (Nat.add_comm _ _)

variable {n : ℕ}

theorem equality_cap [Infinite K] (hn : η ≠ 0) (line : OpenLine K S)
    (dim : ∀ f ∈ S, finrank K (atZ a η f) = n) (hf : f ∈ S)
    (one : words a η r = 1) (orth : r ⬝ᵥ f = 0)
    (eq : 3*n = 12 + 2*finrank K (fullZ a η)) :
    finrank K (allProducts a η) + finrank K (fullZ a η) ≤ 12+n := by
  let _ : Nonempty I := by
    by_contra no
    let _ : IsEmpty I := not_nonempty_iff.mp no
    have n := words_injective a η hn
    obtain ⟨u,un⟩ := exists_ne (0 : V K)
    exact un (n (Subsingleton.elim _ _))
  have rn : r ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at one;exact one)
  let P := coordinateHyperplane r
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ rn)
  have live : (S ∩ (P : Set (V K))).Nonempty := ⟨f,hf,orth⟩
  let Q := defect a η
  have size (x : V K) (hx : x ∈ S ∩ (P : Set (V K))) : finrank K (fibre Q x) = n :=
    (fibre_dim a η r one x ((dotProduct_comm _ _).trans hx.2)).trans (dim x hx.1)
  obtain ⟨u,hu,all⟩ := triple_equality Q S line P dp live n size
    (by rw [b_dim a η hn,show finrank K Q.ker = _ from core_dim a η hn r one];exact eq)
  rw [show finrank K Q.ker = _ from core_dim a η hn r one] at hu
  have upper := full_product_cap hn _ all
  change finrank K (allProducts a η) ≤ 12 + finrank K (Q.flip u).range at upper
  omega

theorem full_product_lower (prep : Prepared a η) : 15 ≤ finrank K (allProducts a η) := by
  have dm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ prep.hη),Fintype.card_fin]
  have db := b_dim a η prep.hη
  have growth := coordinate_product_growth_of_noZeroDivisors (Rank344.M a η) (B0 a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) prep.hnz
  unfold allProducts
  omega

theorem equality_row [Infinite K] (G : Window a η S n)
    (eq : 3*n = 12 + 2*finrank K (fullZ a η)) :
    ∃ c : I → Kˣ, Prepared (a.rescale c) η ∧
      finrank K (allProducts (a.rescale c) η) + finrank K (fullZ a η) ≤ 12+n := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := G.center _ hf
  let b := a.rescale c
  have sz (g : V K) (hg : g ∈ S) : finrank K (atZ b η g) = n :=
    (dim_rescaled a η c g).trans (G.dim g hg)
  obtain ⟨u,hu⟩ := rd.core.h1
  have one : words b η (u ᵥ* J) = 1 := hu
  have orth : (u ᵥ* J) ⬝ᵥ f = 0 := by rw [← dotProduct_mulVec,rd.hf,dotProduct_zero]
  rw [← full_dim_rescale a η G.prep.hη c] at eq
  refine ⟨c,as_prepared rd,?_⟩
  rw [← full_dim_rescale a η G.prep.hη c]
  exact equality_cap G.prep.hη G.line sz hf one orth eq

theorem eight_forces_seven [IsAlgClosed K] (G : Window a η S 8)
    (hr : Fintype.card I = 38) (thin : Thin a η) :
    finrank K (fullZ a η) = 7 := by
  have low := G.defect_number
  have hi := full_upper G hr thin
  by_contra ne
  obtain ⟨c,p,h⟩ := equality_row G (by omega)
  have big := full_product_lower p
  omega

end
end High39
#print axioms High39.after_seven
#print axioms High39.eight_forces_seven
