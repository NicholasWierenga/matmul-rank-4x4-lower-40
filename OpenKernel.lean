module

public import FourFull

@[expose] public section

/-! Openness of injectivity after restricting a varying family of
linear maps to a varying kernel of constant dimension. -/
namespace Five39
open Module Moving39
noncomputable section
variable {K Z W X Y U : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup U] [Module K U]

variable (T : U →ₗ[K] Z →ₗ[K] W) (L : U →ₗ[K] X →ₗ[K] Z →ₗ[K] Y)

def observable (u : U) : Prop := ∀ x, (T u).ker ≤ (L u x).ker → x = 0

def augment : U →ₗ[K] (X × (W →ₗ[K] Y)) →ₗ[K] Z →ₗ[K] Y where
  toFun u :=
    { toFun := fun p => L u p.1 - p.2.comp (T u)
      map_add' := by intro p q;rw [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_comp];abel
      map_smul' := by
        intro c p
        rw [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_comp,smul_sub];rfl }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro p
    change L (u+v) p.1 - p.2.comp (T (u+v)) =
      (L u p.1 - p.2.comp (T u)) + (L v p.1 - p.2.comp (T v))
    rw [map_add,map_add,LinearMap.comp_add,LinearMap.add_apply];abel
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro p
    change L (c • u) p.1 - p.2.comp (T (c • u)) = c • (L u p.1 - p.2.comp (T u))
    rw [map_smul,map_smul,LinearMap.comp_smul,LinearMap.smul_apply,smul_sub]

omit [FiniteDimensional K Z] [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K W] in
theorem augment_inj (u : U) (onto : Function.Surjective (T u)) :
    Function.Injective (augment T L u) ↔ observable T L u := by
  constructor
  · intro inj x hx
    obtain ⟨g,hg⟩ := (T u).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    have eq : augment T L u (x,(L u x).comp g) = 0 := by
      apply LinearMap.ext
      intro z
      change L u x z - L u x (g (T u z)) = 0
      rw [← map_sub]
      apply LinearMap.mem_ker.mp
      apply hx
      rw [LinearMap.mem_ker,map_sub,show T u (g (T u z)) = T u z from DFunLike.congr_fun hg _,sub_self]
    exact congrArg Prod.fst (inj (eq.trans (map_zero _).symm))
  · intro obs
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,F⟩ e
    have eq : L u x = F.comp (T u) := sub_eq_zero.mp e
    have kill : x = 0 := obs x (by
      intro z hz
      rw [LinearMap.mem_ker,eq,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero])
    refine Prod.ext kill ?_
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := onto w
    rw [kill,map_zero] at eq
    exact DFunLike.congr_fun eq.symm z

omit [FiniteDimensional K W] in
theorem stable_kernel (u : U) (obs : observable T L u) :
    ∃ G : Set U, OpenLine K G ∧ u ∈ G ∧ ∀ v ∈ G,
      finrank K (T v).ker = finrank K (T u).ker → observable T L v := by
  let A := (T u).range
  obtain ⟨p,hp⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  let R : U →ₗ[K] Z →ₗ[K] A :=
    { toFun := fun v => p.comp (T v)
      map_add' := by intro v w;rw [map_add,LinearMap.comp_add]
      map_smul' := by intro t v;rw [map_smul,LinearMap.comp_smul];rfl }
  have control (z : Z) : R u z = (T u).rangeRestrict z :=
    DFunLike.congr_fun hp ((T u).rangeRestrict z)
  have eq : (R u).ker = (T u).ker := by
    ext z
    rw [LinearMap.mem_ker,control,LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have onto : Function.Surjective (R u) := by
    intro w
    obtain ⟨z,hz⟩ := w.property
    exact ⟨z,(control z).trans (Subtype.ext hz)⟩
  have inj := (augment_inj (W:=A) R L u onto).mpr (fun x hx => obs _ (eq ▸ hx))
  let G := {v | finrank K (R v).ker ≤ finrank K (T u).ker}
  let H := {v | finrank K (augment R L v).ker ≤ 0}
  refine ⟨G ∩ H,(kernel_open _ _).inter (kernel_open _ _),⟨?_,?_⟩,?_⟩
  · change finrank K (R u).ker ≤ _
    rw [eq]
  · change finrank K (augment R L u).ker ≤ 0
    rw [LinearMap.ker_eq_bot.mpr inj,finrank_bot]
  rintro v ⟨hv,hv'⟩ same
  change finrank K (R v).ker ≤ finrank K (T u).ker at hv
  change finrank K (augment R L v).ker ≤ 0 at hv'
  have le : (T v).ker ≤ (R v).ker := by
    intro z hz
    change p (T v z) = 0
    rw [LinearMap.mem_ker.mp hz,map_zero]
  have e := Submodule.eq_of_le_of_finrank_le le (hv.trans_eq same.symm)
  have onto' : Function.Surjective (R v) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have d := (T u).finrank_range_add_finrank_ker
    have b := (R v).finrank_range_add_finrank_ker
    rw [← e,same] at b
    exact Nat.add_right_cancel (b.trans d.symm)
  have hi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hv'))
  exact fun x hx => (augment_inj (W:=A) R L v onto').mp hi x (e ▸ hx)

end
end Five39
