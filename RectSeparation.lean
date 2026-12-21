module

public import RectMerge
public import RectWord
public import RectDirections

@[expose] public section

/-! At equality, a repeated projected direction forces a repeated
pair of inputs, contradicting the 31-product lower bound. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

open Rank344 Rank38
variable [IsAlgClosed K]
variable (hr : Fintype.card I = 31) (n : Normal a η)
variable (safe : initialSafe a η) (dir : MatrixDirectionGeneric a.U η)
variable (nz : ∀ i, a.V i ≠ 0)
include hr n safe dir nz

theorem middle_separate : separateMiddle a := by
  intro i j hij c he
  have prop : ∀ x ∈ rectB a η, x j = c*x i := by
    rintro _ ⟨B,_,rfl⟩
    change trace (a.V j * B) = c * trace (a.V i * B)
    rw [he,Matrix.smul_mul,trace_smul,smul_eq_mul]
  have fill := second_fills a η hr n
  obtain ⟨z,hz,hzn⟩ := active_before _ _ _ fill j (live_rect a η safe nz j)
  have rel := prop z (fill.le (le_mul_of_one_mem _ _ n.one hz))
  have eq (m) (hm : m ∈ M a η) : m i = m j := by
    have e := prop _ (fill.le (Submodule.mul_mem_mul hm hz))
    rw [Pi.mul_apply,Pi.mul_apply,mul_left_comm c,← rel] at e
    exact mul_right_cancel₀ hzn e.symm
  have hU := RectDirection.separated_labels a η n.nonzero n.one dir hr i j
    (word_equal a η n _ _ eq)
  exact cannot_merge a hr i j hij hU c he

theorem points_separate : distinctDirections (points a η) := by
  intro i j hij c he
  have eq := equal_word a η n i j c he
  have fill := second_fills a η hr n
  have active := active_before _ _ _ fill i (live_rect a η safe nz i)
  have nz' : ∀ m ∈ M a η, ∀ w ∈ Z a η, m*w = 0 → m = 0 ∨ w = 0 :=
    fun m hm w hw => n.nz m hm w (fill.le (le_mul_of_one_mem _ _ n.one hw))
  have cut_eq := cut_left (M a η) (Z a η) (sizeM _ _ n.nonzero) n.one
    (by rw [second_ten a η hr n]; decide) nz'
    (by rw [fill,rectB_size _ _ n.nonzero,second_ten a η hr n]) i active
  have sub : cut (M a η) i * Z a η ≤ (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro m hm z _
    obtain ⟨hx,hy⟩ := (mem_cut _ _ _).mp hm
    change m j * z j = 0
    rw [← eq _ hx,hy,zero_mul]
  rw [cut_eq,fill] at sub
  obtain ⟨r,prop⟩ := pair_prop (rectB a η) i j
    (fun _ hx hi => sub ((mem_cut _ _ _).mpr ⟨hx,hi⟩))
  exact middle_separate a η hr n safe dir nz i j hij r (middle_from_word a η safe i j r prop)

theorem normal_presentation : separateMiddle a ∧ presentation a η :=
  ⟨middle_separate a η hr n safe dir nz,
    rect_represented a η hr n (points_separate a η hr n safe dir nz) (live_rect a η safe nz)⟩

end
end Rank39
