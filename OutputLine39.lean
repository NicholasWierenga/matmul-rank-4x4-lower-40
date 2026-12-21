module

public import ConstantSeven

@[expose] public section

/-! Generic evaluation of the output labels detects collinearity.
An evaluated line comes either from proportional matrices or
from matrices with all columns on one line. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

structure RegularOutput (a : Square K I) (f : V K) : Prop where
  live : ∀ i, a.W i *ᵥ f ≠ 0
  dir : MatrixDirectionGeneric a.W f

theorem output_open [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ f ∈ T, RegularOutput a f := by
  obtain ⟨p,np,dir⟩ := direction_open a.W
  obtain ⟨u,hu⟩ := exists_eval_all_ne_zero (fun _ : Unit => p) (fun _ => np)
  let L := fun i => (a.W i).mulVecLin.ker
  have proper (i : I) : L i ≠ ⊤ := by
    intro e
    apply (hn i).2.2
    ext r s
    have h : a.W i *ᵥ Pi.single s 1 = 0 := (show Pi.single s 1 ∈ L i by rw [e];trivial)
    simpa using congrFun h r
  obtain ⟨f,hf,av⟩ := (polynomial_line p).avoid ⟨u,hu ()⟩ L proper
  let T := {g | MvPolynomial.eval g p ≠ 0} ∩ {g | ∀ i, g ∉ L i}
  have op : OpenLine K T := by
    intro g hg x
    refine (((polynomial_line p) g hg.1 x).union
      (Set.finite_iUnion (fun i => outside_open (L i) g (hg.2 i) x))).subset ?_
    intro c hc
    by_cases mem : MvPolynomial.eval (g+c • x) p ≠ 0
    · right
      by_contra bad
      exact hc ⟨mem,fun i => by_contra (fun h => bad (Set.mem_iUnion.mpr ⟨i,h⟩))⟩
    exact Or.inl mem
  exact ⟨T,op,⟨f,hf,av⟩,fun g h => ⟨h.2,dir g h.1⟩⟩

variable {G : Set I}

theorem output_split (reg : RegularOutput a f) (L : Submodule K (V K)) (low : finrank K L ≤ 1)
    (inL : ∀ j ∈ G, a.W j *ᵥ f ∈ L) (i : I) (hi : i ∈ G) :
    (∀ j ∈ G, ∃ c : K, a.W j = c • a.W i) ∨
    (∀ j ∈ G, (a.W j).transpose ∈ matricesInto (S:=Fin 4) L) := by
  let R := matricesInto (S:=Fin 4) L
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (inL i hi))
    (low.trans_eq (finrank_span_singleton (reg.live i)).symm)
  have pair (j : I) (hj : j ∈ G) :
      (∃ c : K, a.W j = c • a.W i) ∨ ((a.W j).transpose ∈ R ∧ (a.W i).transpose ∈ R) := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (inL j hj))
    by_cases same : a.W j = c • a.W i
    · exact Or.inl ⟨c,same⟩
    right
    have cn : c ≠ 0 := fun e => reg.live j (hc.symm.trans (by rw [e,zero_smul]))
    have cert : ∀ x r s, (a.W j *ᵥ x) r * ((c • a.W i) *ᵥ x) s =
        (a.W j *ᵥ x) s * ((c • a.W i) *ᵥ x) r := by
      have h := reg.dir j i (by
        intro u v
        rw [← hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
        ring)
      intro x u v
      rw [smul_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_left_comm _ c,mul_left_comm _ c,h x u v]
    obtain ⟨h₁,h₂⟩ := common_columns (a.W j) (c • a.W i) f _ (reg.live j)
      rfl (by rw [smul_mulVec,hc]) same cert
    have le : Submodule.span K {a.W j *ᵥ f} ≤ L :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (inL j hj)
    rw [transpose_smul] at h₂
    exact ⟨(mem_matricesInto _ _).mpr (((mem_matricesInto _ _).mp h₁).trans le),
      (Submodule.smul_mem_iff R cn).mp ((mem_matricesInto _ _).mpr
        (((mem_matricesInto _ _).mp h₂).trans le))⟩
  by_cases wide : (a.W i).transpose ∈ R
  · right
    intro j hj
    rcases pair j hj with ⟨c,hc⟩|k
    · rw [hc,transpose_smul]
      exact R.smul_mem _ wide
    exact k.1
  exact Or.inl (fun j hj => (pair j hj).resolve_right (fun e => wide e.2))

end
end Length39.Projected
