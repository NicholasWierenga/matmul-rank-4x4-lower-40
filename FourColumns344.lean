module

public import FourLoss344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! When restriction loses a dimension, every column is a fixed
multiple of one pivot up to a common word. -/
namespace Columns
variable (W : I → M4 K)

def value (x : V K) : V K →ₗ[K] (I → K) :=
  LinearMap.pi fun i => (dotProductBilin K K).flip (W i *ᵥ x)

abbrev slot (j : Fin 4) := value W (Pi.single j 1)

omit [Fintype I] in
theorem expand (x g : V K) : value W x g = ∑ j, x j • slot W j g := by
  have eq : x = ∑ j, x j • Pi.single j 1 := by
    funext j
    simp [Pi.single_apply]
  funext i
  change g ⬝ᵥ (W i *ᵥ x) = _
  conv_lhs => rw [eq]
  rw [Matrix.mulVec_sum,dotProduct_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,mulVec_smul,dotProduct_smul]
  rfl

abbrev R (j : Fin 4) (r : V K) := Gen.remainder (slot W j) (slot W) r

theorem sub (j : Fin 4) (r : V K) (x g : V K) (hx : r ⬝ᵥ x = 0) :
    value W x g ∈ R W j r := by
  have eq : value W x g = ∑ k, x k • ((slot W k - r k • slot W j) g) := by
    rw [expand]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_sub,Finset.sum_sub_distrib,
      smul_smul,← Finset.sum_smul,← show x ⬝ᵥ r = ∑ k, x k * r k from rfl,
      dotProduct_comm x r,hx,zero_smul,sub_zero]
  rw [eq]
  apply Submodule.sum_mem
  intro k _
  exact (R W j r).smul_mem _ ((le_iSup (fun l => (slot W l - r l • slot W j).range) k) ⟨g,rfl⟩)

theorem rn (j : Fin 4) (r : V K) (inj : Function.Injective (slot W j))
    (small : finrank K (R W j r) ≤ 1) : r ≠ 0 := by
  rintro rfl
  have le : (slot W j).range ≤ R W j 0 := by
    rintro _ ⟨x,rfl⟩
    apply sub W j 0 _ _ (zero_dotProduct _)
  have d := (Submodule.finrank_mono le).trans small
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at d
  omega

abbrev image (r : V K) := ⨆ i : I, (coordinateHyperplane r).map (W i).mulVecLin

theorem small (j : Fin 4) (r : V K) (rn : r ≠ 0)
    (low : finrank K (R W j r) ≤ 1) :
    finrank K (image W r) ≤ 3 ∧ (finrank K (R W j r) = 0 → image W r = ⊥) := by
  have zero (eq : finrank K (R W j r) = 0) : image W r = ⊥ := by
    apply eq_bot_iff.mpr
    apply iSup_le
    intro i
    rintro _ ⟨x,hx,rfl⟩
    rw [Submodule.mem_bot]
    apply (dotProductEquiv K (Fin 4)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro g
    have mem := sub W j r x g hx
    rw [Submodule.finrank_eq_zero.mp eq,Submodule.mem_bot] at mem
    change (W i *ᵥ x) ⬝ᵥ g = 0
    rw [dotProduct_comm]
    exact congrFun mem i
  refine ⟨?_,zero⟩
  by_cases z : finrank K (R W j r) = 0
  · rw [zero z,finrank_bot];omega
  obtain ⟨v,hv,vn⟩ := (R W j r).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨k,hk⟩ := Function.ne_iff.mp vn
  have line : Submodule.span K {v} = R W j r := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [finrank_span_singleton vn];exact low
  have incl : image W r ≤ (coordinateHyperplane r).map (W k).mulVecLin := by
    apply iSup_le
    intro i
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(v i / v k) • x,Submodule.smul_mem _ _ hx,?_⟩
    apply (dotProductEquiv K (Fin 4)).injective
    apply LinearMap.ext
    intro g
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge (sub W j r x g hx))
    have eq (b) : c * v b = g ⬝ᵥ (W b *ᵥ x) := congrFun hc b
    change (W k *ᵥ ((v i / v k) • x)) ⬝ᵥ g = (W i *ᵥ x) ⬝ᵥ g
    rw [mulVec_smul,smul_dotProduct,smul_eq_mul,dotProduct_comm _ g,dotProduct_comm _ g,← eq,← eq]
    rw [mul_left_comm,div_mul_cancel₀ _ (show v k ≠ 0 from hk)]
  exact (Submodule.finrank_mono incl).trans ((Submodule.finrank_map_le _ _).trans_eq
    (Nat.add_right_cancel (hyper_dim r rn)))

def Good (η : V K) :=
  ∀ E : Submodule K (I → K), finrank K E ≤ 4 →
    (∀ x, Gen.Fits (value W x) η E) →
    (∀ x g, value W x g ∈ E) ∨
    (4 ≤ Fintype.card I ∧ ∃ r : V K, r ≠ 0 ∧ η ∉ image W r ∧
      (finrank K E ≤ 3 → image W r = ⊥))

theorem one (j : Fin 4) :
    Gen (fun η => ∀ E : Submodule K (I → K), finrank K E ≤ 4 →
      Gen.Cut (slot W j) η E → (∀ x, Gen.Fits (value W x) η E) →
      4 ≤ Fintype.card I ∧ ∃ r : V K, r ≠ 0 ∧ η ∉ image W r ∧
      (finrank K E ≤ 3 → image W r = ⊥)) := by
  obtain ⟨r,good⟩ := Gen.combined (slot W j) (slot W)
  apply (good.both ((Gen.preserved (slot W j)).both (Gen.avoid (image W r)))).mono
  intro y hy E hi loss fit
  have rank : 3 + finrank K (R W j r) ≤ finrank K E :=
    hy.1 E hi loss (fun k => fit _)
  have inj := hy.2.1 E loss
  have rn := rn W j r inj (by omega)
  obtain ⟨sm,zero⟩ := small W j r rn (by omega)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  refine ⟨dim,r,rn,?_,fun _ => zero (by omega)⟩
  intro mem
  rw [hy.2.2 mem,finrank_top,show finrank K (V K) = 4 by simp [V]] at sm
  omega

theorem generic : Gen (Good W) := by
  apply (Gen.all (one W)).mono
  intro y good E hi fit
  by_cases h : ∀ j, (slot W j).range ≤ E
  · left
    intro x g
    rw [expand]
    exact E.sum_mem fun j _ => E.smul_mem _ (h j ⟨g,rfl⟩)
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact Or.inr (good j E hi ⟨fit _,hj⟩ fit)
end Columns

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Columns.generic

