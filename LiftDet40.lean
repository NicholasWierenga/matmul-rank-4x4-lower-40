module

public import FiniteValues

@[expose] public section

/-! Complete an injection into a square map by a fixed complement.
A shear removes the upper-right block. -/
namespace Length39.LiftDet
open Module LinearMap
noncomputable section
variable {K X Y Z B : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup B] [Module K B]

theorem reverse (f : X →ₗ[K] Y) (g : Y →ₗ[K] X) :
    (LinearMap.id + f.comp g).det = (LinearMap.id + g.comp f).det := by
  let b := Module.finBasis K X
  let c := Module.finBasis K Y
  rw [← det_toMatrix c,← det_toMatrix b,map_add,map_add,toMatrix_id,toMatrix_id,
    toMatrix_comp c b c,toMatrix_comp b c b,Matrix.det_one_add_mul_comm]

theorem shear (r : Z →ₗ[K] Y) :
    (LinearMap.id + ((LinearMap.inl K Y Z).comp r).comp (LinearMap.snd K Y Z)).det = 1 := by
  rw [reverse]
  have z : (LinearMap.snd K Y Z).comp ((LinearMap.inl K Y Z).comp r) = 0 := by
    ext v
    rfl
  rw [z,add_zero,det_id]

theorem extend (j : X →ₗ[K] Y) (p : Y →ₗ[K] X) (hp : ∀ x, p (j x) = x)
    (J : Module.End K X) :
    (j.comp (J.comp p) + (LinearMap.id - j.comp p)).det = J.det := by
  have eq : j.comp (J.comp p) + (LinearMap.id - j.comp p) =
      LinearMap.id + (j.comp (J-LinearMap.id)).comp p := by
    ext v
    simp only [comp_apply,LinearMap.add_apply,LinearMap.sub_apply,id_apply,map_sub]
    abel
  have e : LinearMap.id + p.comp (j.comp (J - LinearMap.id)) = J := by
    ext v
    simp only [LinearMap.add_apply,comp_apply,LinearMap.sub_apply,id_apply,hp]
    abel
  rw [eq,reverse,e]

variable (j : X →ₗ[K] Y) (p : Y →ₗ[K] X)

def completeMap (A : X →ₗ[K] Y) : Module.End K Y :=
  A.comp p + (LinearMap.id - j.comp p)

def bottom (E : (X × Z) ≃ₗ[K] B) (L : B →ₗ[K] Y) (τ : B →ₗ[K] Z)
    (U : Module.End K Y) : Module.End K (Y × Z) :=
  ((L.prod τ).comp E.toLinearMap).comp (p.prodMap LinearMap.id) +
    ((U.comp (LinearMap.id - j.comp p)).comp (LinearMap.fst K Y Z)).prod 0

theorem identity (hp : ∀ x, p (j x) = x)
    (E : (X × Z) ≃ₗ[K] B) (A : X →ₗ[K] Y) (L : B →ₗ[K] Y) (τ : B →ₗ[K] Z)
    (U : Module.End K Y) (T : X →ₗ[K] B) (R : Z →ₗ[K] B)
    (ht : ∀ x, τ (T x) = 0) (hr : ∀ z, τ (R z) = z)
    (link : ∀ x, L (T x) = U (A x)) :
    U.det * (completeMap j p A).det = (bottom j p E L τ U).det *
      (E.symm.toLinearMap.comp (T.coprod R)).det := by
  let J := E.symm.toLinearMap.comp (T.coprod R)
  let i := j.prodMap (LinearMap.id : Module.End K Z)
  let q := p.prodMap (LinearMap.id : Module.End K Z)
  let H := i.comp (J.comp q) + (LinearMap.id - i.comp q)
  have d : H.det = J.det := extend i q (fun x => Prod.ext (hp x.1) rfl) J
  let F := U.comp (completeMap j p A)
  let S := LinearMap.id +
    ((LinearMap.inl K Y Z).comp (L.comp R)).comp (LinearMap.snd K Y Z)
  have eq : (bottom j p E L τ U).comp H = S.comp (F.prodMap LinearMap.id) := by
    apply LinearMap.ext
    rintro ⟨y,z⟩
    let a := J (p y,z)
    have e : H (y,z) = (j a.1 + (y - j (p y)),a.2) := by
      change (j a.1 + (y - j (p y)),a.2 + (z-z)) = _
      rw [sub_self,add_zero]
    have pp : p (j a.1 + (y - j (p y))) = a.1 := by
      rw [map_add,map_sub,hp,hp,sub_self,add_zero]
    have val : E a = T (p y) + R z := E.apply_symm_apply _
    rw [comp_apply,e]
    change (L (E (p (j a.1 + (y - j (p y))),a.2)) +
        U (j a.1 + (y - j (p y)) - j (p (j a.1 + (y - j (p y))))),
      τ (E (p (j a.1 + (y - j (p y))),a.2)) + 0) =
        (U (A (p y) + (y-j (p y))) + L (R z),z+0)
    rw [pp,Prod.mk.eta,val,add_sub_cancel_left,map_add L,link,map_add τ,ht,hr,zero_add,
      map_add U (A _)]
    exact Prod.ext (add_right_comm _ _ _) rfl
  have he := congrArg LinearMap.det eq
  rw [det_comp,det_comp,d,show S.det = 1 from shear _,one_mul,det_prodMap,det_id,mul_one] at he
  rw [show F = U.comp (completeMap j p A) from rfl,det_comp] at he
  exact he.symm

end
end Length39.LiftDet
#print axioms Length39.LiftDet.identity
