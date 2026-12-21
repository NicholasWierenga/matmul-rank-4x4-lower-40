module

public import GlobalRatio
public import MMRank.GenericHyperplane
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

/-! Specializing the ratio lemma to classes of maps modulo a fixed space.
Injectivity at one row gives a rich family of transverse slices. -/

namespace DefectRatio
open MMRank Matrix Module
noncomputable section

variable {K S : Type*} [Field K] [AddCommGroup S] [Module K S]

variable {D : Submodule K ((Fin 4 → K) →ₗ[K] S)} {a u : (Fin 4 → K)}

def rowRead (D : Submodule K ((Fin 4 → K) →ₗ[K] S)) : (Fin 4 → K) →ₗ[K] D →ₗ[K] S where
  toFun v := (LinearMap.applyₗ v).domRestrict D
  map_add' := by intros; apply LinearMap.ext; intro d; exact map_add d.val _ _
  map_smul' := by intros; apply LinearMap.ext; intro d; exact map_smul d.val _ _

def simpleClass (D : Submodule K ((Fin 4 → K) →ₗ[K] S)) :
    (Fin 4 → K) →ₗ[K] S →ₗ[K] (((Fin 4 → K) →ₗ[K] S) ⧸ D) where
  toFun f := D.mkQ.comp (LinearMap.smulRightₗ (dotProductBilin K K f))
  map_add' := by intros;rw [map_add,map_add,LinearMap.comp_add]
  map_smul' := by intros;rw [map_smul,map_smul,LinearMap.comp_smul];rfl

theorem simple_eq (f : (Fin 4 → K)) (s : S) :
    simpleClass D f s = D.mkQ ((dotProductBilin K K f).smulRight s) := rfl

theorem read_slice (inj : Function.Injective (rowRead D u)) (p : (Fin 4 → K)) :
    ∃ H : (((Fin 4 → K) →ₗ[K] S) ⧸ D) →ₗ[K] S, ∀ f ∈ coordinateHyperplane u, ∀ s,
      H (simpleClass D f s) = (p ⬝ᵥ f) • s := by
  let L := (rowRead D u).leftInverse
  let T : ((Fin 4 → K) →ₗ[K] S) →ₗ[K] S :=
    LinearMap.applyₗ p - (rowRead D p).comp (L.comp (LinearMap.applyₗ u))
  have sub : D ≤ T.ker := by
    intro d hd
    let y : D := ⟨d,hd⟩
    change d p - rowRead D p (L (rowRead D u y)) = 0
    rw [show L (rowRead D u y) = y from
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) y]
    exact sub_self _
  refine ⟨D.liftQ T sub,?_⟩
  intro f hf s
  have z : f ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans hf
  rw [simple_eq,Submodule.mkQ_apply,Submodule.liftQ_apply]
  change (f ⬝ᵥ p) • s - rowRead D p (L ((f ⬝ᵥ u) • s)) = _
  rw [z,zero_smul,map_zero,map_zero,sub_zero,dotProduct_comm]

theorem slice_from_row (inj : Function.Injective (rowRead D u)) (an : a ≠ 0)
    (ha : a ∈ coordinateHyperplane u) :
    Nonempty (Slice ((simpleClass D).domRestrict (coordinateHyperplane u))
      (⟨a,ha⟩ : coordinateHyperplane u)) := by
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ an
  obtain ⟨H,read⟩ := read_slice inj p
  refine ⟨⟨(dotProductBilin K K p).domRestrict _,hp,H,fun v s => read v.val v.property s,?_,?_⟩⟩
  · intro v vn x y e
    obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ (show v.val ≠ 0 from fun z => vn (Subtype.ext z))
    obtain ⟨J,readJ⟩ := read_slice inj q
    have E : J (simpleClass D v.val x) = J (simpleClass D v.val y) := congrArg J e
    rwa [readJ _ v.property,readJ _ v.property,hq,one_smul,one_smul] at E
  · rintro v w out x ⟨y,h⟩
    have vo : w.val ∉ Submodule.span K {v.val} := by
      intro mem
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
      exact out (Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext hc⟩)
    obtain ⟨φ,nz,sub⟩ := Submodule.exists_le_ker_of_notMem vo
    let q := (dotProductEquiv K (Fin 4)).symm φ
    have eq (z : (Fin 4 → K)) : q ⬝ᵥ z = φ z :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply φ) z
    obtain ⟨J,readJ⟩ := read_slice inj q
    have E : J (simpleClass D v.val y) = J (simpleClass D w.val x) := congrArg J h
    have z : φ v.val = 0 := sub (Submodule.subset_span (Set.mem_singleton _))
    rw [readJ _ v.property,readJ _ w.property,eq,eq,z,zero_smul] at E
    exact (smul_eq_zero.mp E.symm).resolve_left nz

variable [Infinite K] [FiniteDimensional K D]

omit [Infinite K] in
theorem finite_bad_rows (inj : Function.Injective (rowRead D u)) (y : (Fin 4 → K)) :
    Set.Finite {c : K | ¬ Function.Injective (rowRead D (y-c • u))} := by
  let L := (rowRead D u).leftInverse
  let T : End K D := L.comp (rowRead D y)
  apply T.finite_hasEigenvalue.subset
  intro c h
  have bad : (rowRead D (y-c • u)).ker ≠ ⊥ := fun e => h (LinearMap.ker_eq_bot.mp e)
  obtain ⟨d,hd,dn⟩ := (Submodule.ne_bot_iff _).mp bad
  apply End.hasEigenvalue_iff.mpr
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨d,End.mem_eigenspace_iff.mpr ?_,dn⟩
  have e := LinearMap.mem_ker.mp hd
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero] at e
  change L (rowRead D y d) = _
  rw [e,map_smul,show L (rowRead D u d) = d from
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) d]

theorem rich_of_injective (inj : Function.Injective (rowRead D u))
    (an : a ≠ 0) (ha : a ⬝ᵥ u = 0) : Rich (simpleClass D) a := by
  intro v out
  obtain ⟨φ,nz,sub⟩ := Submodule.exists_le_ker_of_notMem out
  let y := (dotProductEquiv K (Fin 4)).symm φ
  have eq (z : (Fin 4 → K)) : y ⬝ᵥ z = φ z :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply φ) z
  have avoid : Set.Finite {c : K | (y-c • u) ⬝ᵥ v = 0} := by
    apply Set.Subsingleton.finite
    intro c hc d hd
    change (y-c • u) ⬝ᵥ v = 0 at hc
    change (y-d • u) ⬝ᵥ v = 0 at hd
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,eq,sub_eq_zero] at hc hd
    have nn : u ⬝ᵥ v ≠ 0 := fun h => nz (by rw [hc,h,mul_zero])
    exact mul_right_cancel₀ nn (hc.symm.trans hd)
  obtain ⟨c,hc⟩ := ((finite_bad_rows inj y).union avoid).exists_notMem
  have good : Function.Injective (rowRead D (y-c • u)) := by_contra (fun h => hc (Or.inl h))
  have nv : (y-c • u) ⬝ᵥ v ≠ 0 := fun h => hc (Or.inr h)
  have yn : y-c • u ≠ 0 := fun h => nv (by rw [h,zero_dotProduct])
  have aa : a ∈ coordinateHyperplane (y-c • u) := by
    change (y-c • u) ⬝ᵥ a = 0
    rw [sub_dotProduct,smul_dotProduct,eq,dotProduct_comm u a,ha,smul_zero,sub_zero]
    exact sub (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨_,aa,nv,?_,slice_from_row good an aa⟩
  have h := finrank_coordinateHyperplane_add_one _ yn
  rw [Fintype.card_fin] at h
  omega

theorem quotient_rank {A L : (Fin 4 → K) →ₗ[K] (((Fin 4 → K) →ₗ[K] S) ⧸ D)}
    (inj : Function.Injective (rowRead D u)) (an : a ≠ 0) (ha : a ⬝ᵥ u = 0)
    (out : A a ∉ (simpleClass D a).range)
    (atA : Linked (simpleClass D a) (A a) (L a))
    (gen : ∀ v, Set.Finite {t : K |
      ¬ Linked (simpleClass D (a+t • v)) (A (a+t • v)) (L (a+t • v))}) :
    ∃ l : K, ∃ s : S, L a = l • A a + simpleClass D a s ∧
      finrank K (L - l • A - (simpleClass D).flip s).range ≤ 1 :=
  corrected_rank (by simp) (rich_of_injective inj an ha) out atA gen

end
end DefectRatio
#print axioms DefectRatio.quotient_rank
