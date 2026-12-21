module

public import FourReadings

@[expose] public section

/-! Block evaluation is injective on a pool with a common live
row. This transfers annihilator dimensions to the physical maps. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

abbrev Maps (K : Type*) [Field K] := V K →ₗ[K] V K
variable {D : Submodule K (Maps K)}

theorem occupied (prep : Prepared a η) (N : Submodule K (I → K))
    (rn : r ≠ 0) (live : Live a η s)
    (at_r : ∀ z ∈ N, words a η r * z ∈ B0 a η)
    (at_s : ∀ z ∈ N, words a η s * z ∈ B0 a η)
    (L : Submodule K (V K)) (kill : ∀ z ∈ N, ∀ x ∈ L, x ᵥ* block a η z r = 0) :
    finrank K N ≤ (4 - finrank K L) * 3 := by
  let T := ((block a η).flip r).domRestrict N
  have mem (z : N) : T z ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) ∧
      a.toCoefficients.beta (T z) = words a η r * z.val := by
    obtain ⟨B,hB,e⟩ := at_r z.val z.property
    change a.toCoefficients.beta.leftInverse (words a η r * z.val) ∈ _ ∧
      a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (words a η r * z.val)) = _
    rw [← e,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]
    exact ⟨hB,rfl⟩
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro z hz
    have zero := (mem z).2.symm
    rw [hz,map_zero] at zero
    have mul : words a η r * (words a η s * z.val) = 0 := by
      rw [mul_left_comm,zero,mul_zero]
    have nr : words a η r ≠ 0 :=
      fun h => rn (words_injective a η prep.hη (h.trans (map_zero _).symm))
    have h := (prep.hnz _ (words_mem _ _ r) _ (at_s z.val z.property) mul).resolve_left nr
    apply Subtype.ext
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left (live i)
  exact image_bound (Z:=N) prep.hη T inj (fun z => (mem z).1) L
    (fun z => kill z.val z.property)

omit [Fintype I] in
theorem blocked_matrix {x : V K} {B : M4 K}
    (all : ∀ y : V K, (B *ᵥ y) ⬝ᵥ x = 0) : x ᵥ* B = 0 := by
  funext i
  have e := all (Pi.single i 1)
  rwa [dotProduct_comm, dotProduct_mulVec,dotProduct_single,mul_one] at e

abbrev evalAt (D : Submodule K (Maps K)) (r : V K) :=
  (LinearMap.applyₗ (M₂:=V K) r).domRestrict D

theorem full_in {z : I → K} (hz : z ∈ fullZ a η) (y : V K) :
    column a η z y ∈ fullMaps a η :=
  Submodule.subset_span ⟨z,hz,y,rfl⟩

theorem projected_in {z : I → K} (hz : z ∈ atZ a η f) (y : V K) :
    (column a η z y).domRestrict (coordinateHyperplane f) ∈ projectedMaps a η f :=
  Submodule.subset_span ⟨z,hz,y,rfl⟩

theorem two_at (A : Setting a η S v) (rn : r ≠ 0) :
    2 ≤ finrank K (evalAt (fullMaps a η) r).range := by
  let L := coordinateOrthogonal (evalAt (fullMaps a η) r).range
  obtain ⟨p,hp⟩ := unit_row A.window.prep
  have live : Live a η p := fun i => by rw [hp];exact one_ne_zero
  have hi := occupied A.window.prep (fullZ a η) rn live
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ r))
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ p))
    L (fun z hz x hx => blocked_matrix (fun y => hx _ ⟨⟨_,full_in hz y⟩,rfl⟩))
  unfold L at hi
  rw [A.core,finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact (show ∀ n : ℕ, 5 ≤ (4-(4-n))*3 → 2 ≤ n by omega) _ hi

end
end High39.Last
