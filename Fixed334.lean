module

public import Block334

@[expose] public section

/-! A single normalization at z = 3 fixes the compatible pencil
for every other z = 3 normalization, including the growing case. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I)

theorem test_shift (s : I → Kˣ) (G : Set I) :
    (a.rescale s).toCoefficients.supportedTestImage G = a.toCoefficients.supportedTestImage G := by
  have aux : (a.rescale s).toCoefficients.supportedTests G = a.toCoefficients.supportedTests G := by
    ext C
    rw [Coefficients.mem_supportedTests,Coefficients.mem_supportedTests]
    have eq (i : I) : (a.rescale s).toCoefficients.gamma C i ≠ 0 ↔ a.toCoefficients.gamma C i ≠ 0 :=
      Set.ext_iff.mp (a.gamma_rescale_support s C) i
    have eq' (i : I) : (a.rescale s).toCoefficients.gamma C i = 0 ↔ a.toCoefficients.gamma C i = 0 :=
      not_iff_not.mp (eq i)
    simp only [eq']
  rw [Coefficients.supportedTestImage,Coefficients.supportedTestImage,aux]

theorem rescale_mul (s r : I → Kˣ) : (a.rescale s).rescale r = a.rescale (s*r) := by
  cases a with
  | mk b he =>
    cases b
    simp [ExactAlgorithm.rescale,Coefficients.rescale,smul_smul,mul_comm]

theorem rescale_between (s r : I → Kˣ) : (a.rescale s).rescale (s⁻¹*r) = a.rescale r := by
  rw [rescale_mul,mul_inv_cancel_left]

variable [IsAlgClosed K] (η : P K) (w : Window a η) (hz : finrank K (Z a η) = 3)
include w hz

theorem eval_full (u : P K) (G : Set I) (g : Growing a η u G) :
    ∀ y ∈ coordinateOrthogonal (a.toCoefficients.supportedTestImage G),
      ∃ C ∈ compatible a η, C u = y := by
  let T := compatible a η
  let _ : AddCommGroup T := Submodule.addCommGroup (R := K) (M := Col K) _
  let ev : T →ₗ[K] S K := (LinearMap.applyₗ u).comp T.subtype
  have inj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C h
    by_contra n
    have cn : C.val ≠ 0 := fun e => n (Subtype.ext e)
    exact g.nonzero ((three_inj a η w hz C.val C.property cn)
      ((show C.val u = 0 from h).trans (map_zero _).symm))
  have sub : ev.range ≤ coordinateOrthogonal (a.toCoefficients.supportedTestImage G) := by
    rintro _ ⟨C,rfl⟩
    exact eval_orth a η w hz u G g.letters C.val C.property
  have eq : ev.range = coordinateOrthogonal (a.toCoefficients.supportedTestImage G) := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.finrank_range_of_inj inj,finrank_coordinateOrthogonal,Fintype.card_fin]
    have h := test_rows a η w hz u G g
    exact (Nat.sub_le_sub_left h 4).trans_eq (three_dim a η w hz).symm
  rw [← eq]
  rintro _ ⟨C,rfl⟩
  exact ⟨C.val,C.property,rfl⟩

theorem fixed_growth (growth : finrank K (E a η) = finrank K (D a η) + 1)
    (s : I → Kˣ) (θ : P K) (W : Window (a.rescale s) θ)
    (Z' : finrank K (Z (a.rescale s) θ) = 3) :
    compatible (a.rescale s) θ ≤ compatible a η := by
  obtain ⟨v,G,g₀,_⟩ := growing a η w growth
  obtain ⟨u,g,zero⟩ := global_zero a η w v G g₀
  obtain ⟨t,ht⟩ := atom_floor a η w (live a η w)
  obtain ⟨f⟩ := Three.last_frame a η t w hz ht
  have miss (i : I) (hi : i ∈ G) : word (a.rescale s) θ u i = 0 := by
    change trace ((scale s i • a.U i) * vecMulVec θ u) = 0
    rw [Matrix.smul_mul,trace_smul,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      dotProduct_mulVec,zero i hi,zero_dotProduct,smul_zero]
  intro D hd
  have du := eval_orth (a.rescale s) θ W Z' u G miss D hd
  rw [test_shift] at du
  obtain ⟨C,hc,eq⟩ := eval_full a η w hz u G g (D u) du
  suffices C = D by rwa [← this]
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply orth_zero _ f.y f.expansion
  intro j
  rw [dotProduct_sub,sub_eq_zero]
  apply mul_left_cancel₀ (atom_off_plane a η w growth u G g (t j))
  rw [atom_eval a η w _ C hc,eq]
  exact (atom_eval (a.rescale s) θ W ((t j).rescale s) D hd u x).symm

theorem fixed_three (s : I → Kˣ) (θ : P K) (W : Window (a.rescale s) θ)
    (Z' : finrank K (Z (a.rescale s) θ) = 3) :
    compatible (a.rescale s) θ = compatible a η := by
  apply Submodule.eq_of_le_of_finrank_le
  · by_cases growth : finrank K (E a η) = finrank K (D a η) + 1
    · exact fixed_growth a η w hz growth s θ W Z'
    have lo := w.low
    have de := w.de
    have hi := w.ehigh
    have dd : finrank K (E a η) ≤ finrank K (D a η) := by omega
    have eq : E a η = D a η :=
      (Submodule.eq_of_le_of_finrank_le (le_mul_of_one_mem _ _ w.one) dd).symm
    have h := persistent a η w.nonzero w.one w.gen eq θ W.nonzero s W.one
    exact fun _ hD C hC => hD C (h hC)
  rw [three_dim a η w hz,three_dim _ _ W Z']

end
end Rank334

#print axioms Rank334.fixed_three
