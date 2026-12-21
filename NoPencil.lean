module

public import ForcedDrop

@[expose] public section

/-! Vary a center along an affine pencil. Each exceptional row
determines at most one center, so a blocked plane must extend
to a blocked three-space. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable (Q : V K →ₗ[K] V K →ₗ[K] Y)
variable {x y f g b : V K} {S : Set (V K)}

def Small : Prop := ∀ b : V K, b ≠ 0 → finrank K (lineOf Q b) ≤ 2

omit [FiniteDimensional K Y] in
theorem one_center (small : Small Q) (wide : Wide Q f) (inj : Function.Injective (Q x))
    (yo : y ∉ Submodule.span K {x}) (fx : f ⬝ᵥ x = 0) (fy : f ⬝ᵥ y = 0)
    (meet : coordinateHyperplane f ⊓ coordinateHyperplane g = pairSpace x y)
    (c : K) :
    Set.Subsingleton {t : K | ∃ b, b ≠ 0 ∧ 2 ≤ finrank K (inside Q (f+t • g) b) ∧
      Q (y-c • x) b = 0} := by
  rintro t ⟨b,bn,db,hb⟩ s ⟨a,an,da,ha⟩
  by_contra ne
  have yn : y-c • x ≠ 0 := fun h =>
    yo (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  have cap := wide _ yn (by rw [dotProduct_sub,dotProduct_smul,fx,fy,smul_zero,sub_zero])
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show a ∈ (Q (y-c • x)).ker from ha))
    (by rw [finrank_span_singleton an];exact cap)
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp
    (line.ge (show b ∈ (Q (y-c • x)).ker from hb))
  have kn : k ≠ 0 := fun e => bn (by rw [← hk,e,zero_smul])
  have whole : lineOf Q a ≤ coordinateHyperplane (f+s • g) :=
    (Submodule.eq_of_le_of_finrank_le
      (show inside Q (f+s • g) a ≤ lineOf Q a from inf_le_right)
      ((small a an).trans da)).ge.trans inf_le_left
  have sub : inside Q (f+t • g) b ≤ pairSpace x y := by
    rw [← meet]
    intro z hz
    have bz : Q z b = 0 := hz.2
    rw [← hk,map_smul] at bz
    have es : (f+s • g) ⬝ᵥ z = 0 := whole ((smul_eq_zero.mp bz).resolve_left kn)
    have et : (f+t • g) ⬝ᵥ z = 0 := hz.1
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at es et
    have gz : g ⬝ᵥ z = 0 := (mul_eq_zero.mp (show (t-s) * (g ⬝ᵥ z) = 0 by
      linear_combination et - es)).resolve_left (sub_ne_zero.mpr ne)
    rw [gz,mul_zero,add_zero] at et
    exact ⟨et,gz⟩
  have xn : x ≠ 0 := fun h => bn (inj (by rw [h,map_zero];rfl))
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [pairSpace,Submodule.finrank_sup_span_singleton yo,finrank_span_singleton xn]
    exact db)
  have mem : x ∈ inside Q (f+t • g) b := eq.ge
    (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
  exact bn (inj ((show Q x b = 0 from mem.2).trans (map_zero _).symm))

omit [FiniteDimensional K Y] in
theorem no_pencil [IsAlgClosed K] (op : OpenLine K S) (hf : f ∈ S)
    (proper : ∀ g ∈ S, g ≠ 0) (wide : Wide Q f)
    (all : ∀ g ∈ S, HasPlane Q g) (small : Small Q) : False := by
  obtain ⟨b,bn,db⟩ := all f hf
  have fn := proper f hf
  have free : ¬ coordinateHyperplane f ≤ lineOf Q b := by
    intro sub
    have hi := (Submodule.finrank_mono sub).trans (small b bn)
    have d : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
    exact (by decide : ¬(3:ℕ) ≤ 2) (d.ge.trans hi)
  obtain ⟨x,fx,inj⟩ := chart_inj Q wide bn db free
  have xn : x ≠ 0 := fun h => bn (inj (by rw [h,map_zero];rfl))
  obtain ⟨y,g,yo,fy,_,gx,gy,meet⟩ := choose_pair fn xn fx
  have fd : (drops Q x y).Finite := finite_drop (Q x) (Q y)
  let _ : Finite (drops Q x y) := fd.to_subtype
  have exc := Set.finite_iUnion (fun c : drops Q x y =>
    (one_center Q small wide inj yo fx fy meet c.val).finite)
  obtain ⟨t,ht⟩ := ((op f hf g).union exc).exists_notMem
  have good : f+t • g ∈ S := by_contra (fun h => ht (Or.inl h))
  obtain ⟨a,an,da⟩ := all _ good
  obtain ⟨c,hc,eq⟩ := forced_drop Q (proper _ good) inj yo
    (by rw [add_dotProduct,smul_dotProduct,fx,gx,smul_zero,add_zero])
    (by rw [add_dotProduct,smul_dotProduct,fy,gy,smul_zero,add_zero]) an da
  exact ht (Or.inr (Set.mem_iUnion.mpr ⟨⟨c,hc⟩,a,an,da,eq⟩))

end
end High39.Planes
