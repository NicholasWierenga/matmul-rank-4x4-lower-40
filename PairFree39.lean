module

public import ChartPlanes39

@[expose] public section

/-! A chart center may avoid all two-label spans. Two independent
rows of that chart therefore distinguish every pair of distinct
multiplier directions. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

def labelPlane (a : Square K I) (η : V K) (i j : I) :=
  Submodule.span K {pts a η i} ⊔ Submodule.span K {pts a η j}

def PairFree (a : Square K I) (η f : V K) : Prop :=
  ∀ i j : I, f ∉ labelPlane a η i j

theorem pair_open [Infinite K] (prep : Prepared a η) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ f ∈ T, PairFree a η f := by
  let L := fun p : I × I => labelPlane a η p.1 p.2
  have proper (p : I × I) : L p ≠ ⊤ := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {pts a η p.1})
      (Submodule.span K {pts a η p.2})
    rw [finrank_span_singleton (pts_nonzero prep _),finrank_span_singleton (pts_nonzero prep _)] at d
    intro e
    change (Submodule.span K {pts a η p.1} ⊔ Submodule.span K {pts a η p.2} :
      Submodule K (V K)) = ⊤ at e
    rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  have op (p : I × I) := outside_open (L p)
  have ne (p : I × I) : {x | x ∉ L p}.Nonempty := by
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr (proper p))
    exact ⟨x,hx⟩
  obtain ⟨T,t,tn,h⟩ := finite_inter _ op ne
  exact ⟨T,t,tn,fun x hx i j => h x hx (i,j)⟩

theorem same_at (prep : Prepared a η) (gen : PairFree a η f)
    (rn : r ≠ 0) (out : s ∉ Submodule.span K {r})
    (rf : f ⬝ᵥ r = 0) (sf : f ⬝ᵥ s = 0) (i j : I)
    (ri : words a η r i = 0) (si : words a η s i = 0)
    (rj : words a η r j = 0) (sj : words a η s j = 0) :
    same a η i j := by
  let U := Submodule.span K {r} ⊔ Submodule.span K {s}
  let L := coordinateOrthogonal U
  have dl : finrank K L = 2 := by
    unfold L U
    rw [finrank_coordinateOrthogonal,Submodule.finrank_sup_span_singleton out,
      finrank_span_singleton rn,Fintype.card_fin]
  have mem (x : V K) (h₁ : r ⬝ᵥ x = 0) (h₂ : s ⬝ᵥ x = 0) : x ∈ L := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb
    change (c • r + d • s) ⬝ᵥ x = 0
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,h₁,h₂,smul_zero,smul_zero,add_zero]
  have mf := mem f ((dotProduct_comm _ _).trans rf) ((dotProduct_comm _ _).trans sf)
  rw [words_apply] at ri si rj sj
  have cap : labelPlane a η i j ≤ L :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem _ ri si))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem _ rj sj))
  have pm : pts a η j ∈ Submodule.span K {pts a η i} := by
    by_contra bad
    have d : finrank K (labelPlane a η i j) = 2 := by
      unfold labelPlane
      rw [Submodule.finrank_sup_span_singleton bad,finrank_span_singleton (pts_nonzero prep i)]
    exact gen i j ((Submodule.eq_of_le_of_finrank_le cap (by rw [dl,d])).ge mf)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp pm
  obtain ⟨p,hp⟩ := unit_row prep
  have one (k : I) : p ⬝ᵥ pts a η k = 1 := (words_apply a η p k).symm.trans (congrFun hp k)
  have e := one j
  rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one] at e
  rw [e,one_smul] at hc
  intro u
  rw [words_apply,words_apply,hc]

end
end Length39.Projected
