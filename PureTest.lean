module

public import FullTable
public import SevenContains

@[expose] public section

/-! A decomposable test has an invertible first factor. In each
fixed middle direction, such tests lie in at most one dimension. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev onlyRow (a : Square K I) (η : V K) (h : coordinateHyperplane η) :=
  pure K (planeValues a η) (coordinateHyperplane η) h

abbrev allowed (a : Square K I) (η : V K) (h : coordinateHyperplane η) :=
  (fullTable a η).range.comap (onlyRow a η h)

def firstFactor (a : Square K I) (η : V K) :
    V K →ₗ[K] Dual K (planeValues a η) →ₗ[K] Dual K (V K) where
  toFun v := (normalizedRead a η v).dualMap
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ (normalizedRead a η (v+w) x) = φ (normalizedRead a η v x) + φ (normalizedRead a η w x)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro x
    change φ (normalizedRead a η (c • v) x) = c • φ (normalizedRead a η v x)
    rw [map_smul,LinearMap.smul_apply,map_smul]

variable {h : coordinateHyperplane η}

theorem acts (prep : Prepared a η) (hn : h ≠ 0) (φ : Dual K (planeValues a η))
    (hf : φ ∈ allowed a η h) (v : V K) (vn : v ≠ 0)
    (zero : firstFactor a η v φ = 0) : φ = 0 := by
  obtain ⟨z,hz⟩ := hf
  have eq : fromTable a η v (fullTable a η z) = 0 := by
    rw [hz]
    apply rowLinearEquiv.injective
    apply LinearMap.ext
    intro x
    rw [rowLinearEquiv_apply,vecMulLinear_apply,table_row,map_zero,LinearMap.zero_apply]
    change (φ (normalizedRead a η v x) • h.val) = 0
    rw [show φ (normalizedRead a η v x) = 0 from DFunLike.congr_fun zero x,zero_smul]
  have z0 := table_detect prep vn z eq
  rw [z0,map_zero] at hz
  exact pure_inj hn (hz.symm.trans (map_zero _).symm)

theorem one_row_bound [IsAlgClosed K] (prep : Prepared a η) (hn : h ≠ 0) :
    finrank K (allowed a η h) ≤ 1 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let H := allowed a η h
  let B := (((firstFactor a η).flip).domRestrict H).flip
  have nz (v : V K) (φ : H) (e : B v φ = 0) : v = 0 ∨ φ = 0 := by
    by_cases vn : v = 0
    · exact Or.inl vn
    exact Or.inr (Subtype.ext (acts prep hn φ.val φ.property v vn e))
  let _ : AddCommGroup H := Submodule.addCommGroup (R:=K) (M:=Dual K (planeValues a η)) H
  exact finrank_right_le_one_of_nonsingular_bilinear (K:=K) (T:=V K) (U:=H) (V:=Dual K (V K)) (by simp : finrank K (V K) =
    finrank K (Dual K (V K))) B nz

theorem pure_killed (prep : Prepared a η) (hn : h ≠ 0)
    (φ : Dual K (planeValues a η)) (pn : φ ≠ 0) (z : fullZ a η)
    (e : fullTable a η z = onlyRow a η h φ) (i : I) (zero : z.val i = 0) :
    middle a η i h = 0 := by
  let M := (firstFactor a η).flip φ
  have inj : Function.Injective M :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv =>
      by_contra (fun vn => pn (acts prep hn φ ⟨z,e⟩ v vn hv))))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp : finrank K (V K) = finrank K (Dual K (V K)))).mp inj
  funext j
  obtain ⟨v,hv⟩ := sur (LinearMap.proj j)
  have ev := label_pure v i φ h
  change a.toCoefficients.beta (fromTable a η v (onlyRow a η h φ)) i =
    M v (middle a η i h) at ev
  rw [← e,table_realize,beta_realize,Pi.mul_apply,zero,mul_zero,hv] at ev
  exact ev.symm

end
end High39
