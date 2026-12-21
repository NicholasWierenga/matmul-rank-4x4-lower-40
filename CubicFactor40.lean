module

public import CubicOpen40
public import CubicPencil40

@[expose] public section

/-! A common factor forces all evaluated words on its multiples
into a fixed code. A quadratic factor makes the code zero. For
a linear factor the changing planes contradict the pencil bound. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

namespace Event
variable [IsAlgClosed K] (A : Event a η S)
include A


theorem saturated :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, (∃ u v, Coprime (A.chart f u) (A.chart f v)) ∧
        finrank K A.U + 5 ≤ finrank K (raw A.U (A.chart f)) := by
  obtain ⟨w,hw,high⟩ := A.limits.saturated
  obtain ⟨V,op,ne,good⟩ := A.triple_open w hw
  obtain ⟨W,ow,nw,cop⟩ := A.pair_open
  exact ⟨S ∩ (V ∩ W),A.base.win.line.inter (op.inter ow),
    meet_open _ _ A.base.win.line (op.inter ow) A.base.win.live (meet_open _ _ op ow ne nw),
    Set.inter_subset_left,fun f hf => ⟨cop _ hf.2.2,high.ge.trans (good _ hf.2.1)⟩⟩

omit [IsAlgClosed K] in
theorem fills {g : K[X]} {d : ℕ} (gn : g ≠ 0) (inc : A.U ≤ piece g (d+1))
    (bound : d+5 ≤ finrank K (raw A.U (A.chart f))) :
    raw A.U (A.chart f) = piece g (d+4) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply iSup_le
    rintro x _ ⟨w,hw,rfl⟩
    rw [show d+4 = 3+(d+1) by omega]
    exact piece_mul (A.chart_mem f x) (inc hw)
  rw [piece_dim gn]
  exact bound

omit [IsAlgClosed K] in
theorem multiples {g : K[X]} {d : ℕ} (hg : g ∈ H K (6-d)) (gn : g ≠ 0)
    (lo : 4 ≤ d) (hi : d ≤ 5) :
    finrank K ((piece g (d-3)).comap A.cubics) = d-2 := by
  have inj : Function.Injective A.cubics :=
    fun _ _ e => A.model.P.injective (Subtype.ext e)
  have sub : piece g (d-3) ≤ A.cubics.range := by
    rintro _ ⟨w,hw,rfl⟩
    have h : g*w ∈ H K 3 := by
      rw [show 3 = (6-d)+(d-3) by omega]
      exact Forms.mul hg hw
    exact ⟨A.model.P.symm ⟨_,h⟩,congrArg Subtype.val (A.model.P.apply_symm_apply _)⟩
  rw [(Submodule.equivMapOfInjective _ inj ((piece g (d-3)).comap A.cubics)).finrank_eq,
    Submodule.map_comap_eq,inf_eq_right.mpr sub,piece_dim gn]
  omega

theorem fixed (hf : f ∈ S) {d : ℕ} (lo : 4 ≤ d) {g : K[X]}
    (full : raw A.U (A.chart f) = piece g (d+4))
    (cop : ∃ u v, Coprime (A.chart f u) (A.chart f v))
    (x : V K) (hx : x ∈ (piece g (d-3)).comap A.cubics) (fx : f ⬝ᵥ x = 0)
    (z) (hz : z ∈ atZ a η f) :
    words a η x * z ∈ fixedCode a η A.Y := by
  obtain ⟨u,v,h⟩ := cop
  let X : coordinateHyperplane f := ⟨x,fx⟩
  have closure (y : K[X]) (hy : y ∈ H K 7) : A.chart f X*y ∈ raw A.U (A.chart f) := by
    rw [full,show d+4=(d-3)+7 by omega]
    exact Forms.combine (m:=d-3) (n:=7) (show A.chart f X ∈ piece g (d-3) from hx) hy
  apply in_code hz fx
  intro r hr y
  have hide := vanish (A.chart_mem f) h (A.fitting hf)
    (show A.U ≤ H K 7 from inf_le_right) inf_le_left X closure _ (projected_in hz y)
  exact hide r hr

omit [IsAlgClosed K] in
theorem injective (hf : f ∈ S) {x : V K} (xn : x ≠ 0) (fx : f ⬝ᵥ x = 0) [Infinite K] :
    Function.Injective ((LinearMap.mulLeft K (words a η x)).domRestrict (atZ a η f)) := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units A.base.win A.base.size hf
  have ff : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have nz : words a η x ≠ 0 := fun e => xn (words_injective _ _ A.base.win.prep.hη
    (e.trans (map_zero _).symm))
  apply (injective_iff_map_eq_zero _).mpr
  intro z e
  exact Subtype.ext ((Section.alive_product A.base.win ⟨_,ff⟩ live
    _ ⟨_,fx,rfl⟩ _ z.property e).resolve_left nz)

theorem no_code {H : Submodule K (V K)} {B : Submodule K (I → K)}
    (dh : 2 ≤ finrank K H) (db : finrank K B ≤ 3)
    (large : 2 ≤ finrank K B → finrank K H = 3)
    (sub : B ≤ B0 a η)
    {T : Set (V K)} (op : OpenLine K T) (ne : T.Nonempty) (inc : T ⊆ S)
    (hide : ∀ f ∈ T, ∀ x ∈ H, f ⬝ᵥ x = 0 → ∀ z ∈ atZ a η f, words a η x * z ∈ B) :
    False := by
  have big : 2 ≤ finrank K B := by
    obtain ⟨f,hf⟩ := ne
    have fn := (A.base.win.center _ (inc hf)).1
    have e := Submodule.finrank_sup_add_finrank_inf_eq H (coordinateHyperplane f)
    have sup := (H ⊔ coordinateHyperplane f).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at sup
    have q : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
    rw [q] at e
    obtain ⟨x,hx,xn⟩ := (H ⊓ coordinateHyperplane f).ne_bot_iff.mp
      (Submodule.one_le_finrank_iff.mp (by omega))
    let F := (LinearMap.mulLeft K (words a η x)).domRestrict (atZ a η f)
    have inside : F.range ≤ B := by
      rintro _ ⟨z,rfl⟩
      exact hide _ hf _ hx.1 hx.2 _ z.property
    have h := Submodule.finrank_mono inside
    rw [LinearMap.finrank_range_of_inj (A.injective (inc hf) xn hx.2),A.base.win.dim _ (inc hf)] at h
    exact h
  obtain ⟨p,hp,pn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  let L := {f | f ∉ coordinateHyperplane p}
  have lo : OpenLine K L := outside_open _
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ pn
  have ln : L.Nonempty := ⟨g,fun h => zero_ne_one ((show p ⬝ᵥ g = 0 from h).symm.trans
    ((dotProduct_comm p g).trans hg))⟩
  apply incidence_two A.base.win.prep (large big) sub db (op.inter lo)
    (meet_open T L op lo ne ln) (fun f hf h => hf.2 ((dotProduct_comm p f).trans (h hp)))
  intro f hf x hx y hy xn _ fx fy
  let M := ((LinearMap.mulLeft K (words a η x)).domRestrict (atZ a η f)).codRestrict B
    (fun z => hide f hf.1 _ hx fx _ z.property)
  have inj : Function.Injective M := fun u v h =>
    A.injective (inc hf.1) xn fx (congrArg Subtype.val h)
  have inside : M.range ≤ (FiveFour.step a η B x y).ker := by
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨_,hide f hf.1 _ hy fy _ z.property,mul_left_comm _ _ _⟩
  have h := Submodule.finrank_mono inside
  rw [LinearMap.finrank_range_of_inj inj,A.base.win.dim _ (inc hf.1)] at h
  exact h

theorem no_common (common : Limits.CommonFactor A.U (finrank K A.U)) : False := by
  obtain ⟨g,hg,gn,sub⟩ := common
  obtain ⟨T,op,ne,inc,big⟩ := A.saturated
  let H := (piece g (finrank K A.U - 3)).comap A.cubics
  let B := fixedCode a η A.Y
  have sz := A.sizes
  have dim := A.dimensions
  have dh : finrank K H = finrank K A.U - 2 := A.multiples hg gn sz.1 sz.2
  have db : finrank K B = 3*(4 - finrank K A.Y) := code_dim _ _ _ A.base.win.prep.hη
  apply A.no_code (H:=H) (B:=B) (by omega) (by omega) (by omega)
    (code_sub _ _ _) op ne inc
  intro f hf
  exact A.fixed (inc hf) sz.1 (A.fills gn sub (big f hf).2) (big f hf).1

theorem quintic : finrank K A.U = 4 ∧ ∃ g ∈ H K 5, g ≠ 0 ∧ piece g 2 ≤ A.U :=
  A.limits.classify.resolve_right A.no_common

end Event

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Event.quintic
