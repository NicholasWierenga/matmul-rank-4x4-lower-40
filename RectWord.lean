module

public import RectTop
public import ProductConic
public import NoConicFamily

@[expose] public section

/-! Relate the rectangular conductors to the word space generated
by the normalized first evaluations. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

open Rank344

def rectWord : Three K →ₗ[K] (I → K) :=
  a.toCoefficients.alpha.comp (vecMulVecBilin K K η)

theorem rectWord_value (u : Three K) (i : I) :
    rectWord a η u i = u ⬝ᵥ points a η i :=
  a.toCoefficients.alpha_hyperplaneInput_apply η _ i

theorem rectWord_inj (hη : η ≠ 0) : Function.Injective (rectWord a η) := by
  intro u v he
  apply hyperplaneInput_injective η hη
  exact Subtype.ext (a.alpha_injective he)

theorem rectWord_range (hη : η ≠ 0) : (rectWord a η).range = M a η := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,(hyperplaneInput η u).property,rfl⟩
  · rintro _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hη ⟨A,hA⟩
    exact ⟨u,congrArg a.toCoefficients.alpha (congrArg Subtype.val hu)⟩

theorem nonzero_points (n : Normal a η) (i : I) : points a η i ≠ 0 := by
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η n.nonzero n.one
  intro h
  have e := hu i
  rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at e
  exact zero_ne_one e

theorem word_equal (n : Normal a η) (i j : I) (he : ∀ m ∈ M a η, m i = m j) :
    points a η i = points a η j := by
  funext k
  have h := he (rectWord a η (Pi.single k 1)) (by
    rw [← rectWord_range a η n.nonzero]; exact ⟨_,rfl⟩)
  rwa [rectWord_value,rectWord_value,single_dotProduct,single_dotProduct,one_mul,one_mul] at h

theorem equal_word (n : Normal a η) (i j : I) (c : K)
    (he : points a η i = c • points a η j) : ∀ m ∈ M a η, m i = m j := by
  have all (m) (hm : m ∈ M a η) : m i = c * m j := by
    rw [← rectWord_range a η n.nonzero] at hm
    obtain ⟨u,rfl⟩ := hm
    rw [rectWord_value,rectWord_value,he,dotProduct_smul,smul_eq_mul]
  have e := all 1 n.one
  rw [Pi.one_apply,Pi.one_apply,mul_one] at e
  exact fun m hm => by simpa only [← e,one_mul] using all m hm

theorem rect_represented [IsAlgClosed K] (hr : Fintype.card I = 31)
    (n : Normal a η) (dist : distinctDirections (points a η))
    (live : ∀ i, active (rectB a η) i) : presentation a η := by
  have range := rectWord_range a η n.nonzero
  have eq := second_fills a η hr n
  rw [← range] at eq
  exact product_conic (Z a η) (rectB a η) (points a η) (rectWord a η)
    (rectWord_inj a η n.nonzero) (rectWord_value a η) (nonzero_points a η n) dist
    (by rw [range]; exact n.one) (by omega) (second_ten a η hr n)
    (rectB_size a η n.nonzero) eq live (by rw [range]; exact n.nz)

end
end Rank39
