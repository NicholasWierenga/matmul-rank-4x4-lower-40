module

public import LocalFour40
public import NoFixedThree40
public import ColumnsThree40

@[expose] public section

/-! Exclusion of the three-column case with three full and four projected second words. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three
variable {D : Submodule K (Maps K)}
theorem no_fixed_pencil_four [IsAlgClosed K] (G : Window a η S 4)
    (variableZ : finrank K (fullZ a η) ≤ 4) (small : finrank K D ≤ 2)
    (fixed : OftenFixed a η S D) : False := by
  have rank (r : V K) (rn : r ≠ 0) : 2 ≤ finrank K (evalAt D r).range := by
    obtain ⟨U,op,live,good⟩ := many_centers ((evalAt D r).ker.finrank_le.trans small) rn
    obtain ⟨f,hf,fr,p,fp,lp⟩ := avoid_labels G.prep op live rn
    obtain ⟨fn,fi⟩ := good f hf
    have pn : p ≠ 0 := by
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I from by
        have low := Rank39.square_bound a
        omega)
      exact fun e => lp i (by rw [e,map_zero];rfl)
    obtain ⟨g,hg,out,gr,gp⟩ := another_center op hf fn rn pn fr fp
    obtain ⟨gn,gi⟩ := good g hg
    have := two_compatible G fixed fn gn out fi gi fr gr fp gp rn lp
    omega
  have nz (r : V K) (x : D) (e : D.subtype.flip r x = 0) : r = 0 ∨ x = 0 := by
    by_cases rn : r = 0
    · exact Or.inl rn
    have low := rank r rn
    have d := (evalAt D r).finrank_range_add_finrank_ker
    change finrank K (evalAt D r).range + finrank K (evalAt D r).ker = finrank K D at d
    have inj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show finrank K (evalAt D r).ker = 0 by omega))
    exact Or.inr (inj (e.trans (map_zero _).symm))
  have lim := finrank_right_le_one_of_nonsingular_bilinear
    (K:=K) (T:=V K) (U:=D) (V:=V K) rfl D.subtype.flip nz
  obtain ⟨r,rn⟩ := exists_ne (0 : V K)
  exact (by decide : ¬ (2:ℕ) ≤ 1) ((rank _ rn).trans
    ((evalAt D r).finrank_range_le.trans lim))


theorem scale_full_maps (a : Square K I) (η : V K) (hn : η ≠ 0) (c : I → Kˣ) :
    fullMaps (a.rescale c) η ≤ fullMaps a η := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  obtain ⟨z,rfl⟩ := (coordinateScale c).surjective x
  have eq : coordinateScale c z ∈ fullZ (a.rescale c) η ↔ z ∈ fullZ a η := by
    rw [fullZ_iff _ _ hn,fullZ_iff _ _ hn]
    simp_rw [rescale_product]
    rfl
  have e : (High39.Last.column (a.rescale c) η (coordinateScale c z) y).comp LinearMap.id =
      High39.Last.column a η z y := by
    apply LinearMap.ext
    intro u
    change a.toCoefficients.beta.leftInverse (words (a.rescale c) η u * coordinateScale c z) *ᵥ y =
      a.toCoefficients.beta.leftInverse (words a η u * z) *ᵥ y
    rw [rescale_product]
  rw [e]
  exact full_in (eq.mp hx) y

theorem FieldData.no_three [CharZero K] [IsAlgClosed K] (rect : RectBound K 3 33)
    (A : FieldData a η S) (full : finrank K (fullZ a η) = 3) : False := by
  have cap := A.full_cap_two rect full
  have low := A.lower
  by_cases ex : ∃ f ∈ S, 3 ≤ finrank K (projectedMaps a η f)
  · obtain ⟨f,hf,high⟩ := ex
    obtain ⟨fn,c,J,R,_,rd,_⟩ := A.data.win.center f hf
    have small := Chart.four_three A rect hf rd (le_antisymm (A.upper _ hf) high)
    have d := (full_dim_rescale a η rd.core.hη c).trans full
    have h := Three.full_count rect rd A.data.size small ((by decide : 1 ≤ 3).trans d.ge)
    rw [d] at h
    have tiny := (Submodule.finrank_mono (scale_full_maps a η rd.core.hη c)).trans cap
    omega
  apply no_fixed_pencil_four (D:=fullMaps a η) A.data.win (by omega) cap
  obtain ⟨U,op,live,sub,good⟩ := A.preserve le_rfl (cap.trans (by decide))
  intro T top ne
  obtain ⟨f,ft,fu⟩ := meet_open _ _ top op ne live
  have fs : f ∈ S := sub fu
  refine ⟨f,⟨ft,fs⟩,?_⟩
  apply (Submodule.eq_of_le_of_finrank_le (mapped_full a η f) ?_).ge
  rw [good f fu]
  exact (Nat.le_of_lt_succ (lt_of_not_ge (fun h => ex ⟨f,fs,h⟩))).trans low

end
end Length39.Four

#print axioms Length39.Four.FieldData.no_three
