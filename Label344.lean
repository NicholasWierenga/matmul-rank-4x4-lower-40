module

public import Mark344

@[expose] public section

/-! A label through a drop gives a pure direction when its reading
has zero diagonal part. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

abbrev Output (K : Type*) [Field K] := V K →ₗ[K] Three K

def Pure (B : Response K Y) (m : Form K) : Prop :=
  ∃ (l : Module.Dual K Y) (σ : Module.Dual K (V K)), σ ≠ 0 ∧
    ∀ v x, l (B v x) = m v * σ x

def Reading (B : Response K Y) (m : Form K) (W : Output K)
    (R : Y →ₗ[K] Three K) (s : Module.Dual K (V K)) :=
  ∀ v x, m v • W x = R (B v x) + s x • v

def along (σ : Module.Dual K (V K)) (W : Output K) := σ.ker ≤ W.ker

variable {I : Type*}
structure Labels (B : Response K Y) (u : Three K) (b : V K)
    (m : I → Form K) (W : I → Output K) : Prop where
  reg : Regular B
  un : u ≠ 0
  bn : b ≠ 0
  hit : B u b = 0
  unit : ∃ t, ∀ i, m i t = 1
  through : ∀ i, m i u = 0
  live : ∀ i, W i ≠ 0
  unique : ∀ i j, m i = m j → ∀ c : K, W i = c • W j → i = j
  cap : ∀ σ : Module.Dual K (V K), σ ≠ 0 → {i | along σ (W i)}.ncard ≤ 2
  read : ∀ i, ∃ R s, Reading B (m i) (W i) R s

variable {B : Response K Y} {u : Three K} {b : V K}
    {m : I → Form K} {W : I → Output K}

omit [FiniteDimensional K Y] in
theorem pure_of_reading {p : Form K} {A : Output K} {R : Y →ₗ[K] Three K}
    (h : ∀ v x, p v • A x = R (B v x)) (non : A ≠ 0) : Pure B p := by
  have ex : ∃ x, A x ≠ 0 := by by_contra! e;exact non (LinearMap.ext e)
  obtain ⟨x,xn⟩ := ex
  obtain ⟨g,gn,_⟩ := Submodule.exists_le_ker_of_notMem
    (show A x ∉ (⊥ : Submodule K (Three K)) from xn)
  refine ⟨g.comp R,g.comp A,fun e => gn (DFunLike.congr_fun e x),?_⟩
  intro v y
  rw [LinearMap.comp_apply,← h,map_smul,smul_eq_mul,LinearMap.comp_apply]

variable (d : Labels B u b m W)
include d

omit [FiniteDimensional K Y] in
theorem form_nonzero (i : I) : m i ≠ 0 := by
  obtain ⟨t,h⟩ := d.unit
  exact fun e => zero_ne_one (by rw [← h i,e];rfl)

omit [FiniteDimensional K Y] in
theorem full_at (i : I) :
    ∃ w, m i w = 0 ∧ Function.Injective (B w) ∧ w ∉ Submodule.span K {u} := by
  obtain ⟨w,hw,inj⟩ := d.reg.full _ (form_nonzero d i)
  refine ⟨w,hw,inj,?_⟩
  intro e
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp e
  apply d.bn
  apply inj
  rw [← hr,map_smul,LinearMap.smul_apply,d.hit,smul_zero,map_zero]

omit [FiniteDimensional K Y] in
theorem digit {i : I} {R : Y →ₗ[K] Three K} {s : Module.Dual K (V K)}
    (read : Reading B (m i) (W i) R s) (k : Form K) (ku : k u = 0) :
    k.comp R ∈ fiber B u ∧ mark B b (k.comp R) = k (W i b) • m i := by
  have zero : s b = 0 := by
    have h := read u b
    rw [d.through,d.hit,map_zero,zero_smul,zero_add] at h
    exact (smul_eq_zero.mp h.symm).resolve_right d.un
  constructor
  · apply fiber_iff.mpr
    intro x
    have h := congrArg k (read u x)
    rw [d.through,zero_smul,map_zero,map_add,map_smul,ku,smul_zero,add_zero] at h
    exact h.symm
  apply LinearMap.ext
  intro v
  have h := congrArg k (read v b)
  rw [zero,zero_smul,add_zero,map_smul,smul_eq_mul,mul_comm] at h
  exact h.symm

end
end Rect33.Five

#print axioms Rect33.Five.digit

