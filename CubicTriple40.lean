module

public import CubicDual40
public import CubicPencil40

@[expose] public section

/-! Three pairs of row arguments force at least eight
independent relations in a single evaluation kernel. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}


variable {x y b : V K} {B : Submodule K (I → K)}
variable {D : Submodule K (Relations K I)} {H : Submodule K (V K)}

abbrev pick (f : V K) : Relations K I →ₗ[K] I → K := LinearMap.applyₗ f

def edge (a : Square K I) (η x y : V K) : (I → K) →ₗ[K] Relations K I :=
  (tensor x).comp (FiveFour.times a η y) - (tensor y).comp (FiveFour.times a η x)

theorem edge_val (a : Square K I) (η x y : V K) (w : I → K) (p : V K) :
    edge a η x y w p = (x ⬝ᵥ p) • (words a η y*w) - (y ⬝ᵥ p) • (words a η x*w) := rfl

theorem times_injective (prep : Prepared a η) (sub : B ≤ B0 a η)
    (xn : x ≠ 0) : Function.Injective ((FiveFour.times a η x).domRestrict B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w h
  have nz : words a η x ≠ 0 := fun e => xn (words_injective a η prep.hη (e.trans (map_zero _).symm))
  exact Subtype.ext ((prep.hnz _ (words_mem a η x) _ (sub w.property) h).resolve_left nz)

theorem edge_injective (prep : Prepared a η) (sub : B ≤ B0 a η)
    (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    Function.Injective ((edge a η x y).domRestrict B) := by
  obtain ⟨p,hp,px⟩ := unit_separate y x out
  apply (injective_iff_map_eq_zero _).mpr
  intro w h
  have eq : edge a η x y w.val p = 0 := DFunLike.congr_fun h p
  rw [edge_val,dotProduct_comm x p,dotProduct_comm y p,hp,px,zero_smul,one_smul,
    zero_sub,neg_eq_zero] at eq
  exact times_injective prep sub xn (eq.trans (map_zero ((FiveFour.times a η x).domRestrict B)).symm)

theorem small_step (prep : Prepared a η) (sub : B ≤ B0 a η)
    (db : finrank K B = 3) (F : Submodule K (I → K)) (small : finrank K F ≤ 4)
    (xn : x ≠ 0)
    (hx : B.map (FiveFour.times a η x) ≤ F) (hy : B.map (FiveFour.times a η y) ≤ F) :
    2 ≤ finrank K (FiveFour.step a η B x y).ker := by
  let P := B.map (FiveFour.times a η x)
  have dp : finrank K P = 3 := by
    unfold P
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (times_injective prep sub xn),db]
  have d := count_kernel P.mkQ F
  rw [Submodule.ker_mkQ,inf_eq_right.mpr hx,dp] at d
  have le : (FiveFour.step a η B x y).range ≤ F.map P.mkQ := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,hy ⟨w.val,w.property,rfl⟩,rfl⟩
  have low := Submodule.finrank_mono le
  have high := low.trans ((show ∀ n m : ℕ,n+3=m → m≤4 → n≤1 by omega) _ _ d small)
  have size := (FiveFour.step a η B x y).finrank_range_add_finrank_ker
  omega

theorem eight [IsAlgClosed K] (prep : Prepared a η) (sub : B ≤ B0 a η)
    (db : finrank K B = 3) (dh : finrank K H = 3)
    (incl : ∀ x ∈ H, ∀ y ∈ H, ∀ w ∈ B, edge a η x y w ∈ D) : 8 ≤ finrank K D := by
  by_contra! low
  obtain ⟨p,hp,pn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  let T := {f | f ∉ coordinateHyperplane p}
  have op : OpenLine K T := outside_open _
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ pn
  have ne : T.Nonempty := ⟨g,fun h => zero_ne_one ((show p ⬝ᵥ g = 0 from h).symm.trans
    ((dotProduct_comm p g).trans hg))⟩
  apply incidence_two prep dh sub db.le op ne (fun f hf h => hf ((dotProduct_comm p f).trans (h hp)))
  intro f hf x hx y hy xn out fx fy
  let R := pick (I:=I) f
  have big : 3 ≤ finrank K (D ⊓ R.ker : Submodule K (Relations K I)) := by
    have le : ((edge a η x y).domRestrict B).range ≤ D ⊓ R.ker := by
      rintro _ ⟨w,rfl⟩
      refine ⟨incl _ hx _ hy _ w.property,?_⟩
      change edge a η x y w.val f = 0
      rw [edge_val,dotProduct_comm x f,dotProduct_comm y f,fx,fy,zero_smul,zero_smul,sub_zero]
    have h := Submodule.finrank_mono le
    rw [LinearMap.finrank_range_of_inj (edge_injective prep sub xn out),db] at h
    exact h
  have small : finrank K (D.map R) ≤ 4 := by
    have h := count_kernel R D
    omega
  have inc (v) (hv : v ∈ H) (fv : f ⬝ᵥ v = 0) :
      B.map (FiveFour.times a η v) ≤ D.map R := by
    rintro _ ⟨w,hw,rfl⟩
    apply (Submodule.smul_mem_iff _ (show p ⬝ᵥ f ≠ 0 from hf)).mp
    refine ⟨_,incl _ hp _ hv _ hw,?_⟩
    change edge a η p v w f = (p ⬝ᵥ f) • (words a η v*w)
    rw [edge_val,dotProduct_comm v f,fv,zero_smul,sub_zero]
  exact small_step prep sub db _ small xn (inc _ hx fx) (inc _ hy fy)

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.eight
