module

public import MovingTable40
public import PencilImage40

@[expose] public section

/-! Almost every second row through a fixed center shares its block image with the lifted table. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section DefectRatio
variable {D : Submodule K (Maps K)}

theorem live_exception {p q : V K} (live : Live a η q) :
    Set.Finite {t : K | ¬ Live a η (p+t • q)} := by
  classical
  have fin (i : I) : Set.Finite {t : K | words a η (p+t • q) i = 0} := by
    apply Set.Subsingleton.finite
    intro u hu t ht
    change words a η (p+u • q) i = 0 at hu
    change words a η (p+t • q) i = 0 at ht
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hu ht
    exact mul_right_cancel₀ (live i) (add_left_cancel (hu.trans ht.symm))
  apply (Set.finite_iUnion fin).subset
  intro t ht
  by_contra h
  exact ht (fun i hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩))

namespace MovingRow
variable (A : MovingRow a η S v D r)
include A

theorem compare [Infinite K] (z : Y a η S r) (y : I → K) (u : V K)
    (he : words a η r * y = words a η r * z.val)
    (mem : words a η u * y ∈ B0 a η) :
    formula a η S r z u = block a η y u := by
  have wn : words a η r ≠ 0 := fun h =>
    A.rn (words_injective _ _ A.setup.jump.window.prep.hη (h.trans (map_zero _).symm))
  have val := A.law z u
  have into : a.toCoefficients.beta (formula a η S r z u) ∈ B0 a η :=
    ⟨_,val.2,rfl⟩
  have eq := (A.setup.jump.window.prep.hnz _ (words_mem _ _ _) _
    ((B0 a η).sub_mem into mem) (by rw [mul_sub,val.1,mul_left_comm (words a η r),he,sub_self])).resolve_left wn
  change _ = a.toCoefficients.beta.leftInverse (words a η u * y)
  rw [← sub_eq_zero.mp eq,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

theorem prefixBlock [Infinite K] (z : Y a η S r) (b : V K)
    (hg : g ∈ atRow S r) (hz : z.val ∈ atZ a η g) :
    restrict g (evaluate b (formula a η S r z)) ∈ D.map (restrict g) := by
  have e : restrict g (evaluate b (formula a η S r z)) =
      (column a η z.val b).domRestrict (coordinateHyperplane g) := by
    apply LinearMap.ext
    intro u
    change formula a η S r z u.val *ᵥ b = block a η z.val u.val *ᵥ b
    have mem : words a η u.val * z.val ∈ B0 a η :=
      ((atZ_iff _ _ _ _).mp hz _ u.property)
    rw [A.compare _ z.val _ rfl mem]
  rw [e,A.setup.fields.fixed _ hg.1]
  exact projected_in hz b

theorem other (hg : g ∈ atRow S r) :
    ∃ f ∈ atRow S r, valueAt a η v f ≠ valueAt a η v g := by
  have low := A.setup.jump.band.values_dim _ hg.1
  obtain ⟨f,hf,diff⟩ := Band.strict_value (Q:=globalDefect a η) (v:=v) (S:=atRow S r)
    (valueAt a η v g) ((show finrank K (valueAt a η v g) < 2 from Nat.lt_succ_of_le low.le).trans_le A.many)
  exact ⟨f,hf,fun h => diff h.le⟩

theorem reaches [Infinite K] (z : Y a η S r) (b : V K)
    (hf : f ∈ atRow S r) (hg : g ∈ atRow S r)
    (diff : valueAt a η v f ≠ valueAt a η v g)
    {p q : V K} (fp : f ⬝ᵥ p = 0) (fq : f ⬝ᵥ q = 0)
    (gp : g ⬝ᵥ p = 0) (_gq : g ⬝ᵥ q ≠ 0) (live : Live a η q)
    (pr : p ∉ Submodule.span K {r}) :
    Set.Finite {t : K | evaluate b (formula a η S r z) (p+t • q) ∉ (evalAt D (p+t • q)).range} := by
  obtain ⟨l,lp,lr⟩ := unit_separate p r pr
  let h := (l ⬝ᵥ q) • g - (g ⬝ᵥ q) • l
  have fr := (dotProduct_comm f r).trans (show r ⬝ᵥ f = 0 from hf.2)
  have gr := (dotProduct_comm g r).trans (show r ⬝ᵥ g = 0 from hg.2)
  apply ((A.setup.distinct_open hf.1 g ⟨hg.1,diff⟩ h).union
    (live_exception (p:=p) live)).subset
  intro t ht
  by_contra e
  have inT : g+t • h ∈ distinct a η v f S := by_contra fun h => e (Or.inl h)
  have lv : Live a η (p+t • q) := by_contra fun h => e (Or.inr h)
  have hr : (g+t • h) ⬝ᵥ r = 0 := by
    simp [h,add_dotProduct,smul_dotProduct,sub_dotProduct,gr,lr]
  have hp : (g+t • h) ⬝ᵥ (p+t • q) = 0 := by
    simp only [h,add_dotProduct,smul_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_smul,
      gp,lp,smul_eq_mul]
    ring
  have fs : f ⬝ᵥ (p+t • q) = 0 := by rw [dotProduct_add,dotProduct_smul,fp,fq,smul_zero,zero_add]
  obtain ⟨y,hy,eq⟩ := A.setup.cover_at hf.1 inT.1 fr hr A.rn fs hp lv inT.2
    (A.rank f hf fr) z.val z.property
  have orth : ∀ u ∈ S ∩ (commonRows r (p+t • q) : Set (V K)), u ⬝ᵥ (p+t • q) = 0 :=
    fun u hu => (dotProduct_comm _ _).trans hu.2.2
  apply ht
  change formula a η S r z (p+t • q) *ᵥ b ∈ _
  rw [A.compare _ y _ eq (incident_in _ orth hy)]
  exact pool_values A.setup.fields.fixed (fun _ hu => hu.1) orth b _ hy

end MovingRow

end
end Length39.Four
