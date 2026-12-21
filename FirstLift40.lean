module

public import FirstDefect40
public import ExtraProduct40

@[expose] public section

/-! The constant defect lifts into an extension by five dimensions
of the space of output words. All its full products annihilate the base. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace FirstFlags
open High39.Growth
variable {v : V K}

abbrev liftSpace (a : Square K I) (η v : V K) (S : Set (V K)) :=
  (valueSpan (diff a η) v S).comap (outputs a).mkQ

theorem embed_lift : outputs a ≤ liftSpace a η v S :=
  by
    intro x hx
    change (outputs a).mkQ x ∈ valueSpan (diff a η) v S
    rw [show (outputs a).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Submodule.zero_mem _

theorem lift_dim (a : Square K I) (η v : V K) (S : Set (V K)) :
    finrank K (liftSpace a η v S) ≤ 16 + finrank K (valueSpan (diff a η) v S) := by
  let L := liftSpace a η v S
  have sub : L.map (outputs a).mkQ ≤ valueSpan (diff a η) v S :=
    Submodule.map_le_iff_le_comap.mpr le_rfl
  have h := count_kernel (outputs a).mkQ L
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show outputs a ≤ L from embed_lift)] at h
  have d : finrank K (outputs a) = 16 := by
    rw [outputs,a.finrank_range_gamma,Fintype.card_fin]
  rw [d,add_comm] at h
  exact h.ge.trans (Nat.add_le_add_left (Submodule.finrank_mono sub) _)

theorem generated_in (hη : η ≠ 0) (A : Rich (diff a η) v S n) :
    generated (diff a η) S ≤ conductor (liftSpace a η v S) (Rank344.M a η) := by
  apply iSup_le
  intro f y hy
  apply mem_conductor.mpr
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨w,hw⟩ := hyperplaneInput_surjective η hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η w).val = B from congrArg Subtype.val hw]
  change diff a η y w ∈ valueSpan (diff a η) v S
  rw [fibre_value (diff a η) f.val y hy v (A.good _ f.property) w]
  exact Submodule.smul_mem _ _ ⟨y,fibre_in _ _ f.property hy,rfl⟩

theorem lift_orth [Infinite K] (p : Prepared a η) (op : OpenLine K S)
    (ne : S.Nonempty) (A : Rich (diff a η) v S n)
    (same : ∀ f ∈ S, values (diff a η) v f = valueSpan (diff a η) v S) :
    liftSpace a η v S ≤ coordinateOrthogonal (B0 a η) := by
  intro y hy
  have atker (f : V K) (hf : f ∈ S) (u : V K) (hu : f ⬝ᵥ u = 0) :
      words a η u * y ∈ coordinateOrthogonal (B0 a η) := by
    have h : (outputs a).mkQ y ∈ values (diff a η) v f := (same f hf).ge hy
    obtain ⟨x,hx,e⟩ := h
    have ex : y - words a η v * x ∈ outputs a :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change (outputs a).mkQ (y - words a η v * x) = 0
        rw [map_sub]; exact sub_eq_zero.mpr e.symm)
    have sub := Small.full_orth a η
    have inN : words a η u * x ∈ outputs a :=
      (Submodule.Quotient.mk_eq_zero _).mp (hx u hu)
    have a₁ := sub (Submodule.mul_mem_mul (words_mem a η u) ex)
    have a₂ := sub (Submodule.mul_mem_mul (words_mem a η v) inN)
    rw [mul_sub,mul_left_comm (words a η u) (words a η v) x] at a₁
    exact (Submodule.sub_mem_iff_left _ a₂).mp a₁
  obtain ⟨f,hf⟩ := ne
  have fn : f ≠ 0 := fun e => A.good _ hf (by rw [e,zero_dotProduct])
  obtain ⟨g,hg,out⟩ := Band.escape op (show S.Nonempty from ⟨f,hf⟩)
    (show finrank K (Submodule.span K {f}) ≤ 3 by rw [finrank_span_singleton fn];decide)
  obtain ⟨t,tn,zero⟩ := separate_row _ _ out
  obtain ⟨u,one⟩ := unit_row p
  let c := (g ⬝ᵥ u) / (g ⬝ᵥ t)
  have kg := atker g hg (u-c • t)
    (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ tn,sub_self])
  have kf := atker f hf t (zero f (Submodule.subset_span (Set.mem_singleton _)))
  rw [map_sub,map_smul,one,sub_mul,one_mul,smul_mul_assoc] at kg
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c kf)).mp kg

theorem lift_rigid [Infinite K] (p : Prepared a η) (op : OpenLine K S)
    (ne : S.Nonempty) (A : Rich (diff a η) v S n) :
    ∃ L : Submodule K (I → K), outputs a ≤ L ∧ L ≤ coordinateOrthogonal (B0 a η) ∧
      finrank K L ≤ 21 ∧ 20 ≤ finrank K (conductor L (Rank344.M a η)) := by
  let L := liftSpace a η v S
  let M := Rank344.M a η
  have into : generated (diff a η) S ≤ conductor L M := generated_in p.hη A
  have sub := into.trans (conductor_le_of_one_mem L M p.h1)
  have upper := lift_dim a η v S
  obtain ⟨five,big,same⟩ := A.rigid op ne ((Submodule.finrank_mono sub).trans upper)
  rw [five] at upper
  exact ⟨L,embed_lift,lift_orth p op ne A same,upper,big.trans (Submodule.finrank_mono into)⟩

end FirstFlags
end
end Length39
#print axioms Length39.FirstFlags.lift_rigid
