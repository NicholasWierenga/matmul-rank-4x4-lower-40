module

public import NoSharedImage
public import ImageTest

@[expose] public section

/-! A chart with a plane of parameters sharing one blocked row
either has a common blocked row or contains an injective response. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable (Q : V K →ₗ[K] V K →ₗ[K] Y)
variable {f b : V K}

abbrev lineOf (b : V K) := (Q.flip b).ker
abbrev inside (f b : V K) := coordinateHyperplane f ⊓ lineOf Q b

def Wide (f : V K) : Prop :=
  ∀ v : V K, v ≠ 0 → f ⬝ᵥ v = 0 → finrank K (Q v).ker ≤ 1

def HasPlane (f : V K) : Prop :=
  ∃ b : V K, b ≠ 0 ∧ 2 ≤ finrank K (inside Q f b)

omit [FiniteDimensional K Y] in
theorem chart_inj [IsAlgClosed K] (wide : Wide Q f) (bn : b ≠ 0)
    (dim : 2 ≤ finrank K (inside Q f b))
    (free : ¬ coordinateHyperplane f ≤ lineOf Q b) :
    ∃ x : V K, f ⬝ᵥ x = 0 ∧ Function.Injective (Q x) := by
  by_contra! none
  obtain ⟨u,hu,out⟩ := Set.not_subset.mp free
  let L := Submodule.span K {b}
  obtain ⟨X,hX⟩ := L.exists_isCompl
  let H := inside Q f b
  have eq (v : V K) (hv : v ∈ H) (vn : v ≠ 0) : (Q v).ker = L :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show b ∈ (Q v).ker from hv.2))
      (by rw [finrank_span_singleton bn];exact wide v vn hv.1)).symm
  let A := fun v => (Q v).domRestrict X
  have inj (v : V K) (hv : v ∈ H) (vn : v ≠ 0) : Function.Injective (A v) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    exact Subtype.ext (Submodule.disjoint_def.mp hX.disjoint x.val
      ((eq v hv vn).le (show x.val ∈ (Q v).ker from e)) x.property)
  have mem (v : V K) (hv : v ∈ H) (vn : v ≠ 0) : Q u b ∈ (A v).range := by
    obtain ⟨p,hp⟩ := image_test Q (wide v vn hv.1) bn (show Q v b = 0 from hv.2)
      (u:=u) (fun t => none _ ((coordinateHyperplane f).sub_mem hu
        ((coordinateHyperplane f).smul_mem t hv.1)))
    have cp : p ∈ L ⊔ X := by rw [hX.sup_eq_top];trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp cp
    have z0 := LinearMap.mem_ker.mp ((eq v hv vn).ge hy)
    rw [map_add,z0,zero_add] at hp
    exact ⟨⟨z,hz⟩,hp⟩
  obtain ⟨w,hw,wn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp
    ((by decide : 1 ≤ 2).trans dim))
  have bad : ¬H ≤ Submodule.span K {w} := by
    intro le
    have ub := Submodule.finrank_mono le
    rw [finrank_span_singleton wn] at ub
    exact (by decide : ¬ (2:ℕ) ≤ 1) (dim.trans ub)
  obtain ⟨v,hv,vo⟩ := Set.not_subset.mp bad
  have all (c : K) : v-c • w ∈ H := H.sub_mem hv (H.smul_mem c hw)
  have nz (c : K) : v-c • w ≠ 0 := fun h =>
    vo (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  have aff (c : K) : A v - c • A w = A (v-c • w) := by
    unfold A
    rw [map_sub,map_smul]
    rfl
  exact out (no_common (A v) (A w) (inj w hw wn)
    (fun c => by rw [aff];exact inj _ (all c) (nz c))
    _ (mem w hw wn) (fun c => by rw [aff];exact mem _ (all c) (nz c)))

end
end High39.Planes
