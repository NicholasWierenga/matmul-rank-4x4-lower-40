module

public import TwoCenter40

@[expose] public section

/-! On the common plane of a general pair of centers with distinct defects, all nonzero evaluations are injective. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section Length39.Projected
variable {D : Submodule K (Maps K)} {e : V K}

def distinct (a : Square K I) (η v f : V K) (S : Set (V K)) :=
  {g ∈ S | valueAt a η v f ≠ valueAt a η v g}

namespace FixedJump
variable [Infinite K] (A : FixedJump a η S v D)
include A

omit [Infinite K] in
theorem distinct_open (hf : f ∈ S) : OpenLine K (distinct a η v f S) := by
  let Q := globalDefect a η
  let L := (valueAt a η v f).comap (Q.flip v)
  let T := restrictedWedge Q v L
  let M := {g : V K | finrank K (T g).ker ≤ 3}
  have op : OpenLine K M := kernel_open T 3
  have eq : distinct a η v f S = S ∩ M := by
    ext g
    change (g ∈ S ∧ valueAt a η v f ≠ valueAt a η v g) ↔
      (g ∈ S ∧ finrank K (T g).ker ≤ 3)
    apply and_congr_right
    intro hg
    have size : finrank K (fibre Q g) = 4 := by
      unfold Q
      rw [global_fibre,A.jump.window.dim _ hg]
    have d := restricted_ker Q v L g (A.jump.good g hg)
    have dim : finrank K (T g).ker = finrank K ↥(fibre Q g ⊓ L : Submodule K (I → K)) := by
      rw [← d,Submodule.finrank_map_subtype_eq]
    rw [dim]
    constructor
    · intro neq
      have low : fibre Q g ⊓ L < fibre Q g := by
        apply lt_of_le_not_ge inf_le_left
        intro back
        have sub : valueAt a η v g ≤ valueAt a η v f :=
          Submodule.map_le_iff_le_comap.mpr (back.trans inf_le_right)
        exact neq (Submodule.eq_of_le_of_finrank_le sub
          ((A.jump.band.values_dim _ hf).le.trans_eq (A.jump.band.values_dim _ hg).symm)).symm
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt low).trans_eq size)
    intro low eq
    have sub : fibre Q g ≤ L := Submodule.map_le_iff_le_comap.mp eq.ge
    rw [inf_eq_left.mpr sub,size] at low
    contradiction
  rw [eq]
  exact A.jump.window.line.inter op

def escapeSpace (a : Square K I) (η f : V K) (i j : I) :=
  labelPlane a η i j ⊔ Submodule.span K {f}

theorem second (hf : f ∈ S) (hg : g ∈ S) (diff : valueAt a η v f ≠ valueAt a η v g)
    (rn : r ≠ 0) :
    ∃ e ∈ S, valueAt a η v f ≠ valueAt a η v e ∧ e ⬝ᵥ r ≠ 0 ∧
      ∀ i j, e ∉ escapeSpace a η f i j := by
  let T := distinct a η v f S
  have op := A.distinct_open hf
  have ne : T.Nonempty := ⟨g,hg,diff⟩
  let L := fun ij : I × I => escapeSpace a η f ij.1 ij.2
  have proper (ij : I × I) : L ij ≠ ⊤ := by
    intro h
    have cost := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {pts a η ij.1})
      (Submodule.span K {pts a η ij.2})
    rw [finrank_span_singleton (pts_nonzero A.jump.window.prep _),
      finrank_span_singleton (pts_nonzero A.jump.window.prep _)] at cost
    have dim : finrank K (labelPlane a η ij.1 ij.2) ≤ 2 :=
      (Nat.le_add_right _ _).trans cost.le
    have d : finrank K (L ij) = 4 := by rw [h,finrank_top];simp
    unfold L escapeSpace at d
    rw [Submodule.finrank_sup_span_singleton (A.generic f hf _ _)] at d
    exact (show ∀ n : ℕ, n ≤ 2 → n+1=4 → False by omega) _ dim d
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ rn
  have open' := op.inter (outside_open (coordinateHyperplane r))
  have ne' := meet_open _ _ op (outside_open (coordinateHyperplane r)) ne
    ⟨x,fun h => zero_ne_one ((show r ⬝ᵥ x = 0 from h).symm.trans ((dotProduct_comm _ _).trans hx))⟩
  obtain ⟨e,⟨⟨he,neq⟩,off⟩,good⟩ := open'.avoid ne' L proper
  exact ⟨e,he,neq,fun z => off ((dotProduct_comm r e).trans z),fun i j => good (i,j)⟩

theorem regular_pair (hf : f ∈ S) (he : e ∈ S)
    (diff : valueAt a η v f ≠ valueAt a η v e)
    (avoid : ∀ i j, e ∉ escapeSpace a η f i j)
    (rf : f ⬝ᵥ r = 0) (re : e ⬝ᵥ r = 0) (rn : r ≠ 0) :
    Function.Injective (evalAt D r) := by
  apply A.inject_at hf he rf re rn diff
  intro i hi j hj
  let P := labelPlane a η i j
  have low : finrank K P ≤ 1 := by
    have inside : (escapeSpace a η f i j ⊔ Submodule.span K {e}) ≤ coordinateHyperplane r := by
      have incl (x : V K) (z : x ⬝ᵥ r = 0) : Submodule.span K {x} ≤ coordinateHyperplane r :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr ((dotProduct_comm r x).trans z)
      have kill (i : I) (h : i ∈ slot a η r) : pts a η i ⬝ᵥ r = 0 := by
        rw [dotProduct_comm,← words_apply]
        exact h
      exact sup_le (sup_le (sup_le (incl _ (kill _ hi)) (incl _ (kill _ hj))) (incl _ rf)) (incl _ re)
    have dim := Submodule.finrank_mono inside
    rw [Submodule.finrank_sup_span_singleton (avoid i j),escapeSpace,
      Submodule.finrank_sup_span_singleton (A.generic f hf i j)] at dim
    have d := hyper_dim r rn
    exact (show ∀ n m : ℕ, n+1+1 ≤ m → m+1 = 4 → n ≤ 1 by omega) _ _ dim d
  have sub : Submodule.span K {pts a η i} ≤ P := le_sup_left
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (low.trans_eq (finrank_span_singleton (pts_nonzero A.jump.window.prep _)).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show pts a η j ∈ P from Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  obtain ⟨p,hp⟩ := unit_row A.jump.window.prep
  have hu (k) : p ⬝ᵥ pts a η k = 1 := (words_apply _ _ _ _).symm.trans (congrFun hp k)
  have h := hu j
  rw [← hc,dotProduct_smul,hu i,smul_eq_mul,mul_one] at h
  rw [h,one_smul] at hc
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨u,he⟩ := hyperplaneInput_surjective η A.jump.window.prep.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val he]
  change words a η u i = words a η u j
  rw [words_apply,words_apply,hc]

end FixedJump

end
end Length39.Four
