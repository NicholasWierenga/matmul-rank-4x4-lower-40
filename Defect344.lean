module

public import Independent344
public import WindowShift344

@[expose] public section

/-! An extra dimension of the dual kernel does not remain common
to a second generic column. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

def variableDual (y : I → K) : V K →ₗ[K] Double K where
  toFun v := dualTest a v y
  map_add' := by
    intro v w
    simpa using change_dual a v w 1 y
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro u
    have eq : rectWord a (c • v) u = c • rectWord a v u := by
      funext i
      simp only [rectWord_value,points,mulVec_smul,dotProduct_smul,Pi.smul_apply]
    change rowLinearEquiv (gammaOut a (rectWord a (c • v) u * y)) =
      c • rowLinearEquiv (gammaOut a (rectWord a v u * y))
    rw [eq,smul_mul_assoc,map_smul,map_smul]

def extraBad (y : I → K) := (diagonalSpace K).comap (variableDual a y)

def extract (K : Type*) [Field K] : Double K →ₗ[K] V K :=
  LinearMap.pi fun j => (LinearMap.proj 0).comp
    ((LinearMap.applyₗ (Pi.single j 1 : V K)).comp
      (LinearMap.applyₗ (Pi.single 0 1 : Three K)))

theorem extract_diag (v : V K) : extract K (diagonal K v) = v := by
  funext j
  change ((v ⬝ᵥ Pi.single j 1) • (Pi.single 0 1 : Three K)) 0 = v j
  simp

theorem exact_kernel (hr : Fintype.card I = 32) (y : I → K)
    (zero : ∀ v, dualTest a v y = 0) : y = 0 := by
  apply independent a hr
  intro A
  let L := (gammaOut a).comp ((LinearMap.mulRight K y).comp a.toCoefficients.alpha)
  have e : A = ∑ j, vecMulVec (Pi.single j 1) (A j) := by
    ext i k
    simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
  change L A = 0
  rw [e,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  apply rowLinearEquiv.injective
  rw [map_zero]
  exact DFunLike.congr_fun (zero (Pi.single j 1)) (A j)

theorem proper_bad (hr : Fintype.card I = 32) (y : I → K)
    (out : y ∉ a.toCoefficients.beta.range) : extraBad a y ≠ ⊤ := by
  intro full
  let D := LinearMap.toMatrix' ((extract K).comp (variableDual a y))
  have h (v : V K) : dualTest a v y = diagonal K (D *ᵥ v) := by
    obtain ⟨s,hs⟩ := (show dualTest a v y ∈ diagonalSpace K from
      (show v ∈ extraBad a y by rw [full];exact Submodule.mem_top))
    change dualTest a v y = diagonal K
      (LinearMap.toMatrix' ((extract K).comp (variableDual a y)) *ᵥ v)
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply]
    change dualTest a v y = diagonal K (extract K (dualTest a v y))
    rw [← hs,extract_diag]
  have hz : y - a.toCoefficients.beta D = 0 := by
    apply exact_kernel a hr
    intro v
    have eq := (h v).trans (beta_diagonal a v D).symm
    have e : dualTest a v (y - a.toCoefficients.beta D) + dualTest a v (a.toCoefficients.beta D)
        = dualTest a v (a.toCoefficients.beta D) := by
      rw [← map_add,sub_add_cancel,eq]
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro x
    funext i
    exact add_eq_right.mp (congrArg (fun T : Double K => T w x i) e :
      dualTest a v (y - a.toCoefficients.beta D) w x i +
        dualTest a v (a.toCoefficients.beta D) w x i = dualTest a v (a.toCoefficients.beta D) w x i)
  exact out ⟨D,(sub_eq_zero.mp hz).symm⟩

theorem common_gate (hr : Fintype.card I = 32) (h : Good a η) :
    ∃ L : Submodule K (V K), L ≠ ⊤ ∧
      ∀ v ∉ L, silent a η ⊓ silent a v ≤ sharedB a η v := by
  by_cases low : silent a η ≤ a.toCoefficients.beta.range
  · refine ⟨⊥,bot_ne_top,?_⟩
    intro v _ x hx
    obtain ⟨D,rfl⟩ := low hx.1
    exact ⟨(beta_silent _ _ _).mp hx.1,(beta_silent _ _ _).mp hx.2⟩
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp low
  refine ⟨extraBad a y,proper_bad a hr y out,?_⟩
  have outside : y ∉ rectB a η := by
    rintro ⟨B,_,rfl⟩
    exact out ⟨B,rfl⟩
  have eq : rectB a η ⊔ Submodule.span K {y} = silent a η := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (silent_le a η) ((Submodule.span_singleton_le_iff_mem _ _).mpr hy))
    rw [Submodule.finrank_sup_span_singleton outside,rectB_size a η h.nonzero]
    exact h.high
  intro v avoid x hx
  obtain ⟨_,⟨D,hD,rfl⟩,w,hw,e⟩ := Submodule.mem_sup.mp (eq.ge hx.1)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  subst x
  have cz : c = 0 := by
    by_contra nz
    apply avoid
    change dualTest a v y ∈ diagonalSpace K
    apply ((diagonalSpace K).smul_mem_iff nz).mp
    have zero := LinearMap.mem_ker.mp hx.2
    rw [map_add,map_smul,beta_diagonal] at zero
    exact ⟨-(D *ᵥ v),(map_neg _ _).trans (neg_eq_of_add_eq_zero_right zero)⟩
  rw [cz,zero_smul,add_zero] at hx ⊢
  exact ⟨⟨D,hD,rfl⟩,(beta_silent _ _ _).mp hx.2⟩

end
end Rect33.Two

#print axioms Rect33.Two.common_gate

