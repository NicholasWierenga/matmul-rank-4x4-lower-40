module

public import ActiveAll40

@[expose] public section

/-! The endpoint of four lost dimensions cannot be a minimal-growth
product. Thus the projected conductor has at most one dimension more
than its projected physical product. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {n : ℕ}

theorem active_growth [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (nz : ∀ m ∈ M3 a η J, ∀ d ∈ D3 a η J, m*d = 0 → m = 0 ∨ d = 0)
    (hl : 2 ≤ finrank K (D3 a η J)) (hu : finrank K (D3 a η J) ≤ 9)
    (eq : finrank K (E3 a η J) = finrank K (D3 a η J) + 2)
    (activeAll : ∀ i, active (D3 a η J) i) : False := by
  have fr := rd.core
  have inj := word_injective a η J fr.hη (rows_inj _ _ fr.hR)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj inj]
    simp [P3]
  have overlap : Rank38.overlap (fun i : (Set.univ : Set I) => pts a η i.val) := by
    intro φ ψ hφ hψ
    obtain ⟨hm,mn⟩ := full_eval a η fr.hη φ hφ
    obtain ⟨hn,nn⟩ := full_eval a η fr.hη ψ hψ
    obtain ⟨i,hx,hy⟩ := meet a η fr.hη fr.hnz hr.le _ _ hm hn mn nn
    exact ⟨⟨i,Set.mem_univ _⟩,hx,hy⟩
  obtain ⟨A,_,ha,off⟩ := rd.test Set.univ overlap
  have enough : finrank K (D3 a η J) + 4 ≤
      (evalLabel a η J '' {i | active (D3 a η J) i}).ncard := by
    rw [show {i | active (D3 a η J) i} = Set.univ from Set.eq_univ_of_forall activeAll,Set.image_univ]
    exact (by omega : finrank K (D3 a η J) + 4 ≤ 13).trans (many_directions rect rd hr)
  obtain ⟨N,le,two,four,live⟩ := shorten _ hm fr.h1 (evalLabel a η J)
    (fun i j h => funext fun m => h _ m.property) A ha (D3 a η J)
    hl nz eq (fun i _ => activeAll i) enough
  have val (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ (J *ᵥ pts a η i) := by
    rw [value,← dotProduct_mulVec]
  exact conic_contradiction _ _ off _ inj val _ two four live
    (fun m hm d hd => nz m hm d (le hd))

theorem projected_growth [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (hd : 1 ≤ finrank K (D3 a η J)) :
    finrank K (D3 a η J) + 2 ≤ finrank K (E3 a η J) ∧
    finrank K (D3 a η J) ≤ finrank K (projected a η J) + 1 := by
  have fr := rd.core
  have hi := rows_inj _ _ fr.hR
  have nz := projected_nozero a η J rect rd.nonzero fr.hη fr.hgen hi fr.hg fr.h1 hr.le
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη hi)]
    simp [P3]
  have growth := coordinate_product_growth_of_noZeroDivisors _ _
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (M3 a η J)))
    (Submodule.one_le_finrank_iff.mp hd) nz
  change finrank K (M3 a η J) + finrank K (D3 a η J) ≤ finrank K (E3 a η J) + 1 at growth
  have q := quotient_bound a η J R fr.hR
  have b7 := (projected_budget fr hr).2.2.2
  refine ⟨by omega,?_⟩
  by_contra! h
  exact active_growth rect rd hr nz (by omega) (by omega) (by omega)
    (support_all a η J R fr.hR (by omega) f rd.hf rd.hw)

namespace Good
variable (G : Good a η J R f n)
include G

theorem first_range [Infinite K] (rect : RectBound K 3 33) (hn : n ≤ 2) :
    6 ≤ finrank K (D3 a η J) + n ∧ finrank K (D3 a η J) ≤ 6 ∧
    finrank K (D3 a η J) ≤ finrank K (projected a η J) + 1 ∧
    (finrank K (D3 a η J) = 6 → finrank K (M3 a η J * B0 a η) ≤ 20) := by
  have dz := (projected_budget G.rd.core G.size).1
  rw [G.dim] at dz
  have growth := (projected_growth rect G.rd G.size (by omega)).2
  by_cases d : 5 ≤ finrank K (D3 a η J)
  · obtain ⟨bound,_,_,b⟩ := G.at_five rect d
    have lo := G.row_bound
    omega
  omega

theorem zero_profile [Infinite K] (rect : RectBound K 3 33) (hn : n = 0) :
    6 = finrank K (D3 a η J) ∧
    5 ≤ finrank K (projected a η J) ∧ finrank K (projected a η J) ≤ 6 ∧
    18 ≤ finrank K (M3 a η J * B0 a η) ∧ finrank K (M3 a η J * B0 a η) ≤ 20 ∧
    (finrank K (projected a η J) = 6 →
      finrank K (M3 a η J * B0 a η) = 20 ∧ finrank K (Rank344.D a η) = 3 ∧
      finrank K (Rank344.E a η) = 6) := by
  obtain ⟨dz,dc,bg,_⟩ := G.first_range rect (by omega)
  obtain ⟨cost,dcap,ecap,bcap⟩ := G.at_five rect (by omega)
  have low := product_lower G.rd.core G.size
  rw [G.dim] at low
  have row := G.row_bound
  have bound := extra_product G.rd.core G.size
  have strong := (first_cap rect G.rd G.size).2.2.1
  omega

end Good
end
end Length39.Small

#print axioms Length39.Small.projected_growth
#print axioms Length39.Small.Good.zero_profile

