module

public import ScalePair40
public import PairSpec40
public import ProductCharts40

@[expose] public section

/-! Finiteness of the projective words on the full-support
part of the two-column incidence. No choice of a curve or of a
global section of the moving target is necessary. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

open Length39.Charts
variable {H : Submodule K (V K)}

structure Plane (η : V K) (H : Submodule K (V K)) : Prop where
  dim : finrank K H = 3
  free : ∀ v ∈ H, v ≠ 0 → v ∉ Submodule.span K {η}

omit [Fintype I] in
theorem plane_exists (hn : η ≠ 0) : ∃ H, Plane η H := by
  obtain ⟨H,h⟩ := (Submodule.span K {η}).exists_isCompl
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {η}) H
  rw [h.sup_eq_top,h.inf_eq_bot,finrank_top,finrank_bot,finrank_span_singleton hn,
    show finrank K (V K) = 4 by simp [V]] at dim
  exact ⟨H,by omega,fun v hv vn hy => vn (Submodule.disjoint_def.mp h.disjoint v hy hv)⟩

omit [Fintype I] in
theorem spec_mem {X Z : Type*} [AddCommGroup Z] [Module K Z]
    {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
    {f : X → Z} {z : Z} (S : Submodule K Z) (hf : Spec φ f z)
    (all : ∀ x, f x ∈ S) : z ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact (hf.map S.mkQ).zero (fun x => (Submodule.Quotient.mk_eq_zero _).mpr (all x))

variable [IsAlgClosed K] (A : Scene a η) (E : Model a η)

include A in
theorem local_ratio {X : Type*} (p : X → Point a η)
    {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
    (hu : Spec φ (fun x => (p x).θ) θ) (hz : Spec φ (fun x => (p x).y) y)
    (free : θ ∉ Submodule.span K {η}) (yn : y ≠ 0) (i : I) :
    ∃ d : R, φ d ≠ 0 ∧ d.val * (fun x => (p x).y i * (p x).ratio E) ∈ R := by
  have mem : y ∈ B0 a η := spec_mem _ hz (fun x => (p x).base)
  obtain ⟨b,inj⟩ := A.pack_injective free mem yn
  let j := pack a η θ b y
  obtain ⟨q,hq⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hq' (x) : q (j x) = x := LinearMap.congr_fun hq x
  obtain ⟨d,hd,val⟩ := top_spec a η b j q hu hz
  refine ⟨d,?_,?_⟩
  · rw [val,show LiftDet.completeMap j q (pack a η θ b y) = LinearMap.id by
      change j.comp q + (LinearMap.id - j.comp q) = _
      abel,LinearMap.det_id]
    exact one_ne_zero
  have eq : d.val * (fun x => (p x).y i * (p x).ratio E) =
      (fun x => (p x).y i) *
      (fun x => (LiftDet.bottom j q E (assembly a η b) (target a η (p x).θ) (weight (p x).y)).det) := by
    funext x
    rw [Pi.mul_apply,Pi.mul_apply,hd,mul_left_comm]
    exact congrArg ((p x).y i * ·) ((p x).identity E b j q hq' A.prep.hη)
  rw [eq]
  exact R.mul_mem (hz (LinearMap.proj i)).mem (bottom_spec a η E b j q hu hz).mem

include A in
theorem finite_coord {X : Type*} (p : X → Point a η)
    (P : Plane η H) (inside : ∀ x, (p x).θ ∈ H) (i : I) :
    (Set.range fun x => (p x).y i * (p x).ratio E).Finite := by
  let u := fun x => (p x).θ
  let z := fun x => (p x).y
  have un (x) : u x ≠ 0 := fun e => (p x).out (by rw [show (p x).θ = 0 from e];exact Submodule.zero_mem _)
  have zn (x) : z x ≠ 0 := fun e => (p x).live i (congrFun e i)
  apply finite_product u z un zn
  intro t S ψ v vn hv y yn hy
  let X' := PairPatch u z t
  let w := fun x : X' => (p x.val).scale
    (inv_ne_zero (live u z t x).1) (inv_ne_zero (live u z t x).2)
  have hv' : Spec ψ (fun x => (w x).θ) v := hv
  have hy' : Spec ψ (fun x => (w x).y) y := hy
  have mem : v ∈ H := spec_mem H hv' (fun x => H.smul_mem _ (inside x.val))
  have eq : (fun x : X' => (p x.val).y i * (p x.val).ratio E) =
      (fun x => (w x).y i * (w x).ratio E) :=
    funext (fun x => ((p x.val).ratio_scale E (inv_ne_zero (live u z t x).1)
      (inv_ne_zero (live u z t x).2) A.size i).symm)
  rw [eq]
  exact local_ratio A E w hv' hy' (P.free _ mem vn) yn i

include A in
theorem finite_words {X : Type*} (p : X → Point a η)
    (P : Plane η H) (inside : ∀ x, (p x).θ ∈ H) :
    (Set.range fun x => (p x).ratio E • (p x).y).Finite := by
  let g := fun x i => (p x).y i * (p x).ratio E
  let W := fun i => Set.range (fun x => g x i)
  let _ : ∀ i, Finite (W i) := fun i => (finite_coord A E p P inside i).to_subtype
  let f : ((i:I) → W i) → (I → K) := fun w i => (w i).val
  apply (Set.finite_range f).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => ⟨g x i,x,rfl⟩,?_⟩
  funext i
  exact mul_comm _ _


end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.finite_words
