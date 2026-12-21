module

public import FullReduction

@[expose] public section

/-! A generic projection cannot add a new row tensor along the
single full column. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)
variable (D : End K (V K))

def mismatch (i : I) : (coordinateHyperplane η × K) →ₗ[K] V K :=
  (reading a η D i).comp (LinearMap.fst K (coordinateHyperplane η) K) -
  (LinearMap.snd K (coordinateHyperplane η) K).smulRight (pts a η i)

def clean : Set (V K) := {f | ∀ i, f ∉ (mismatch a η D i).range}

theorem mismatch_eval (i : I) (g : coordinateHyperplane η) (c : K) (u : V K) :
    u ⬝ᵥ mismatch a η D i (g,c) =
      a.toCoefficients.beta (vecMulVec (D u) g.val) i - (words a η u i)*c := by
  change u ⬝ᵥ (reading a η D i g - c • pts a η i) = _
  rw [dotProduct_sub,reading_dot,dotProduct_smul,smul_eq_mul,words_apply,mul_comm]

theorem clean_open : OpenLine K (clean a η D) := by
  intro f hf g
  have fin (i : I) : Set.Finite {t : K | f+t • g ∈ (mismatch a η D i).range} := by
    have exc := Rank38.finite_hit (mismatch a η D i).range f (-g) (hf i)
    exact exc.subset (fun t ht => by
      change f - t • (-g) ∈ (mismatch a η D i).range
      rw [smul_neg,sub_neg_eq_add]
      exact ht)
  apply (Set.finite_iUnion fin).subset
  intro t ht
  by_contra h
  exact ht (fun i hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩))

theorem clean_extension (hn : η ≠ 0) (f : V K) (hf : f ∈ clean a η D)
    (w : I → K) (g : coordinateHyperplane η)
    (e : ∀ u : V K, f ⬝ᵥ u = 0 →
      a.toCoefficients.beta (vecMulVec (D u) g.val) = words a η u * w) : w ∈ fullZ a η := by
  rw [fullZ_iff a η hn]
  intro u
  have all (i : I) : mismatch a η D i (g,w i) = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (line_of_kill f (mismatch a η D i (g,w i)) (by
        intro v hv
        rw [mismatch_eval,e v ((dotProduct_comm f v).trans hv),Pi.mul_apply,sub_self]))
    by_cases cn : c = 0
    · rw [← hc,cn,zero_smul]
    exact (hf i ((Submodule.smul_mem_iff _ cn).mp ⟨(g,w i),hc.symm⟩)).elim
  have eq : a.toCoefficients.beta (vecMulVec (D u) g.val) = words a η u * w := by
    funext i
    have hi := mismatch_eval a η D i g (w i) u
    rw [all,dotProduct_zero] at hi
    exact sub_eq_zero.mp hi.symm
  refine ⟨_,(mem_matricesInto _ _).mpr ?_,eq⟩
  rintro _ ⟨s,rfl⟩
  rw [vecMulLinear_apply,vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ g.property

variable {a η}

theorem Factor.proper (F : Factor a η) (hn : η ≠ 0) (h : fullZ a η ≠ ⊥) (i : I) :
    (mismatch a η F.D i).range ≠ ⊤ := by
  let A := mismatch a η F.D i
  obtain ⟨w,hw,wn⟩ := (fullZ a η).ne_bot_iff.mp h
  let z : fullZ a η := ⟨w,hw⟩
  have ker : (F.row z,w i) ∈ A.ker := by
    apply LinearMap.mem_ker.mpr
    funext j
    have eq := mismatch_eval a η F.D i (F.row z) (w i) (Pi.single j 1)
    rw [← F.eq,beta_realize,Pi.mul_apply,show z.val = w from rfl,sub_self] at eq
    simpa only [single_dotProduct,one_mul,Pi.zero_apply] using eq
  have nz : A.ker ≠ ⊥ := by
    intro he
    rw [he] at ker
    have col : F.row z = 0 := congrArg Prod.fst (show (F.row z,w i) = 0 from ker)
    exact wn (congrArg Subtype.val (F.inj (col.trans (map_zero _).symm)))
  have hi := Submodule.one_le_finrank_iff.mpr nz
  intro full
  have d := A.finrank_range_add_finrank_ker
  rw [show A.range = ⊤ from full,finrank_top,show finrank K (V K) = 4 by simp [V],
    finrank_prod,finrank_self] at d
  have hF := hyper_dim η hn
  omega

end
end Moving39
