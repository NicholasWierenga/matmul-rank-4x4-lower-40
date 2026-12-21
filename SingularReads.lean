module

public import RawCenter
public import AlongPoint

@[expose] public section

/-! Read the defects of a fixed full column on one active label. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (D : End K (V K))

def reading (i : I) : coordinateHyperplane η →ₗ[K] V K :=
  D.toMatrix'.vecMulLinear.comp ((a.V i).vecMulLinear.domRestrict (coordinateHyperplane η))

theorem reading_dot (i : I) (g : coordinateHyperplane η) (u : V K) :
    u ⬝ᵥ reading a η D i g = a.toCoefficients.beta (vecMulVec (D u) g.val) i := by
  change u ⬝ᵥ ((g.val ᵥ* a.V i) ᵥ* D.toMatrix') = trace (a.V i * vecMulVec (D u) g.val)
  rw [dotProduct_comm,← dotProduct_mulVec,LinearMap.toMatrix'_mulVec,← dotProduct_mulVec,
    mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem reading_into {p : V K} (hz : D p = 0) (i : I) :
    (reading a η D i).range ≤ coordinateHyperplane p := by
  rintro _ ⟨g,rfl⟩
  change p ⬝ᵥ reading a η D i g = 0
  rw [reading_dot,hz,zero_vecMulVec,map_zero]
  rfl

theorem reading_cut (p f : V K) (hz : D p = 0)
    (i : I) (hi : p ⬝ᵥ pts a η i ≠ 0)
    (g : coordinateHyperplane η)
    (cut : ∀ u, f ⬝ᵥ u = 0 → words a η u i = 0 →
      a.toCoefficients.beta (vecMulVec (D u) g.val) i = 0) :
    reading a η D i g ∈ Submodule.span K {along p (pts a η i) f} := by
  apply line_of_kill
  intro x hx
  rw [reading_dot]
  let q := pts a η i
  let c := (x ⬝ᵥ q) / (p ⬝ᵥ q)
  have e : (x-c • p) ⬝ᵥ q = 0 := by
    unfold c
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self]
  have h : f ⬝ᵥ (x-c • p) = 0 := by
    rw [dotProduct_comm]
    have he : (x-c • p) ⬝ᵥ along p q f = 0 := by
      rw [sub_dotProduct,smul_dotProduct,show x ⬝ᵥ along p q f = 0 from hx,
        show p ⬝ᵥ along p q f = 0 from along_mem p q hi f,smul_zero,sub_self]
    rwa [along_apply,dotProduct_sub,dotProduct_smul,e,smul_zero,sub_zero] at he
  have hcut := cut _ h (by rw [words_apply];exact e)
  rwa [map_sub,map_smul,hz,smul_zero,sub_zero] at hcut

theorem active_readings (prep : Prepared a η) (p : V K) (pn : p ≠ 0)
    (g : coordinateHyperplane η) (gn : g ≠ 0)
    (u : V K) (kill : ∀ i, p ⬝ᵥ pts a η i ≠ 0 → u ⬝ᵥ reading a η D i g = 0) :
    D u = 0 := by
  have nz : words a η p ≠ 0 := fun h => pn
    (words_injective a η prep.hη (h.trans (map_zero _).symm))
  let B := vecMulVec (D u) g.val
  have mem : a.toCoefficients.beta B ∈ B0 a η := by
    refine ⟨B,?_,rfl⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply]
    unfold B
    rw [vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ g.property
  have h : words a η p * a.toCoefficients.beta B = 0 := by
    funext i
    rw [Pi.mul_apply,words_apply]
    by_cases hi : p ⬝ᵥ pts a η i = 0
    · rw [hi,zero_mul];rfl
    have e := kill i hi
    rw [reading_dot] at e
    rw [show a.toCoefficients.beta B i = 0 from e,mul_zero];rfl
  have hb := (prep.hnz _ (words_mem _ _ p) _ mem h).resolve_left nz
  have mat : vecMulVec (D u) g.val = 0 := a.beta_injective (hb.trans (map_zero _).symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show g.val ≠ 0 from fun e => gn (Subtype.ext e))
  funext j
  have eq : D u j * g.val i = 0 := congrArg (fun M : M4 K => M j i) mat
  exact (mul_eq_zero.mp eq).resolve_right hi

end
end Moving39
