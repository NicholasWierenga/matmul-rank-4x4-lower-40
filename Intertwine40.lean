module

public import NoFlat40
public import NoFive40

@[expose] public section

/-! A nonscalar quotient of two full symmetrizers would act on the
physical first product. Growth applied to kernel and image rules it out. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


def ProductFree (a : Square K I) (η : V K) : Prop :=
  ∀ m ∈ Rank344.M a η, ∀ d ∈ Rank344.D a η, m*d = 0 → m = 0 ∨ d = 0

theorem product_free [IsAlgClosed K] (rect : RectBound K 3 33)
    (A : Refined (a.rescale c) η J R f n) (d : finrank K (Rank344.D a η) = 2)
    (e : finrank K (Rank344.E a η) = 5) : ProductFree a η := by
  have ds := first_dim_scale a η c
  have es : finrank K (Rank344.E (a.rescale c) η) = 5 := by
    rw [star_scale,LinearEquiv.finrank_map_eq,e]
  have free := first_injective rect A.rd A.size A.max es.ge (by omega)
  have me : Rank344.M (a.rescale c) η =
      (Rank344.M a η).map (coordinateScale c).symm.toLinearMap :=
    a.toCoefficients.alphaOn_rescale c (coordinateHyperplane η)
  rw [me,first_scale] at free
  intro m hm x hx kill
  have off : (coordinateScale c).symm m * twoScales c x = 0 := by
    rw [scaled_mul,kill,map_zero]
  rcases free _ ⟨m,hm,rfl⟩ _ ⟨x,hx,rfl⟩ off with h|h
  · exact Or.inl ((coordinateScale c).symm.injective (h.trans (map_zero _).symm))
  · exact Or.inr ((twoScales c).injective (h.trans (map_zero _).symm))

theorem matrix_mem (a : Square K I) (η : V K) (d : Rank344.D a η) (u : V K) :
    Cubic.matrix a η d u ∈ Rank344.Phys a η := by
  change a.toCoefficients.gamma _ ∈ Rank344.E a η
  rw [Cubic.evaluate]
  exact Submodule.mul_mem_mul (words_mem a η u) d.property

theorem star_growth [IsAlgClosed K] (hn : η ≠ 0) (free : ProductFree a η)
    (two : 2 ≤ finrank K (Rank344.D a η))
    (X : Submodule K (V K)) (nz : X ≠ ⊥)
    (T : Submodule K (M4 K))
    (hit : ∀ d : Rank344.D a η, ∀ v ∈ X, Cubic.matrix a η d v ∈ T) :
    finrank K X + 1 ≤ finrank K T := by
  let P := X.map (words a η)
  have dim : finrank K P = finrank K X := by
    rw [show P = X.map (words a η) from rfl,← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext (words_injective a η hn e))
  have pos := Submodule.one_le_finrank_iff.mpr nz
  have low := coordinate_product_growth_of_noZeroDivisors P (Rank344.D a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (by rintro _ ⟨u,_,rfl⟩; exact free _ (words_mem a η u))
  have sub : P * Rank344.D a η ≤ T.map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu,rfl⟩ x hx
    exact ⟨_,hit ⟨x,hx⟩ u hu,Cubic.evaluate a η ⟨x,hx⟩ u⟩
  have up := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  change finrank K (P * Rank344.D a η) ≤ finrank K T at up
  omega

theorem full_sym (hn : η ≠ 0) (mem : F ∈ fullMaps a η) (C : M4 K)
    (hc : C ∈ Rank344.Phys a η) (u v : V K) :
    (u ᵥ* C) ⬝ᵥ F v = (v ᵥ* C) ⬝ᵥ F u := by
  induction mem using Submodule.span_induction with
  | mem X h =>
    obtain ⟨z,hz,y,rfl⟩ := h
    exact Second.compatible hn (to_atZ a η 0 hz) y C hc u v
      (zero_dotProduct _) (zero_dotProduct _)
  | zero => simp
  | add X Y _ _ hx hy => rw [LinearMap.add_apply,LinearMap.add_apply,dotProduct_add,dotProduct_add,hx,hy]
  | smul r X _ hx => rw [LinearMap.smul_apply,LinearMap.smul_apply,dotProduct_smul,dotProduct_smul,hx]

def shiftRows (A : Maps K) : M4 K →ₗ[K] M4 K where
  toFun C := rowLinearEquiv.symm ((rowLinearEquiv C).comp A)
  map_add' := by intro C D;rw [map_add,LinearMap.add_comp,map_add]
  map_smul' := by intro r C;rw [map_smul,LinearMap.smul_comp,map_smul];rfl

theorem intertwine (hn : η ≠ 0) (mF : F ∈ fullMaps a η) (onto : Function.Surjective F)
    (A : Maps K) (mG : F.comp A ∈ fullMaps a η)
    (d : Rank344.D a η) (x : V K) :
    shiftRows A (Cubic.matrix a η d x) = Cubic.matrix a η d (A x) := by
  let C := Cubic.matrix a η d
  have mf := fun v => full_sym hn mF (C v) (matrix_mem a η d v)
  have mg := fun v => full_sym hn mG (C v) (matrix_mem a η d v)
  have s (v w : V K) : v ᵥ* C w = w ᵥ* C v := Cubic.symmetric a η hn d v w
  apply rowLinearEquiv.injective
  change rowLinearEquiv (rowLinearEquiv.symm ((rowLinearEquiv (C x)).comp A)) =
    rowLinearEquiv (C (A x))
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,rowLinearEquiv_apply,rowLinearEquiv_apply,
    Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply]
  funext i
  obtain ⟨w,hw⟩ := onto (Pi.single i 1)
  have eq : (A v ᵥ* C x) ⬝ᵥ F w = (v ᵥ* C (A x)) ⬝ᵥ F w := by
    rw [mf x (A v)]
    change (w ᵥ* C x) ⬝ᵥ (F.comp A) v = _
    rw [mg x w v,s v x,mg v x w,LinearMap.comp_apply,← mf v (A x),s (A x) v]
  rwa [hw,dotProduct_single,dotProduct_single,mul_one,mul_one] at eq

theorem tight_scalar [IsAlgClosed K] (hn : η ≠ 0) (free : ProductFree a η)
    (two : 2 ≤ finrank K (Rank344.D a η)) (five : finrank K (Rank344.E a η) ≤ 5)
    (mF : F ∈ fullMaps a η) (onto : Function.Surjective F)
    (A : Maps K) (mG : F.comp A ∈ fullMaps a η) (bad : A.ker ≠ ⊥) : A = 0 := by
  by_contra ne
  let P := Rank344.Phys a η
  let T := (shiftRows A).domRestrict P
  have kernel := star_growth hn free two A.ker bad (T.ker.map P.subtype) (by
    intro d v hv
    refine ⟨⟨_,matrix_mem a η d v⟩,?_,rfl⟩
    change shiftRows A (Cubic.matrix a η d v) = 0
    rw [intertwine hn mF onto A mG,LinearMap.mem_ker.mp hv,map_zero])
  rw [Submodule.finrank_map_subtype_eq] at kernel
  have img := star_growth hn free two A.range (mt LinearMap.range_eq_bot.mp ne) T.range (by
    rintro d _ ⟨v,rfl⟩
    exact ⟨⟨_,matrix_mem a η d v⟩,intertwine hn mF onto A mG d v⟩)
  have eq := T.finrank_range_add_finrank_ker
  have m := A.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at m
  change _ + _ = finrank K (Rank344.Phys a η) at eq
  rw [Rank344.dim_phys] at eq
  omega

theorem no_invertible [IsAlgClosed K] (hn : η ≠ 0) (free : ProductFree a η)
    (two : 2 ≤ finrank K (Rank344.D a η)) (five : finrank K (Rank344.E a η) ≤ 5)
    (big : 2 ≤ finrank K (fullMaps a η))
    (mF : F ∈ fullMaps a η) (inj : Function.Injective F) : False := by
  have onto := LinearMap.injective_iff_surjective.mp inj
  let E := LinearEquiv.ofBijective F ⟨inj,onto⟩
  have non : F ≠ 0 := by
    obtain ⟨x,xn⟩ := exists_ne (0 : V K)
    exact fun e => xn (inj (by rw [e];rfl))
  have sub : fullMaps a η ≤ Submodule.span K {F} := by
    intro G mG
    let T := E.symm.toLinearMap.comp G
    obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
    obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
    let A := T - t • LinearMap.id
    have ker : A.ker ≠ ⊥ := A.ker.ne_bot_iff.mpr ⟨x,
      (show A x = 0 from sub_eq_zero.mpr hx.apply_eq_smul),hx.2⟩
    have eq : F.comp A = G - t • F := by
      apply LinearMap.ext
      intro v
      change F (E.symm (G v) - t • v) = _
      rw [map_sub,map_smul,show F (E.symm (G v)) = G v from E.apply_symm_apply _]
      rfl
    have mem : F.comp A ∈ fullMaps a η := by
      rw [eq]
      exact (fullMaps a η).sub_mem mG ((fullMaps a η).smul_mem _ mF)
    have zero := tight_scalar hn free two five mF onto A mem ker
    rw [zero,LinearMap.comp_zero,eq_comm] at eq
    exact Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp eq).symm⟩
  have lo := big.trans (Submodule.finrank_mono sub)
  rw [finrank_span_singleton non] at lo
  contradiction

end
end Length39.Three
#print axioms Length39.Three.no_invertible
