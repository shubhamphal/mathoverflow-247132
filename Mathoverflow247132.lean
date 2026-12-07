module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-!
# Uniform Convergence of Riemannian Distances and Conformal Structures

Negative resolution of MathOverflow Question 247132 (Clem., 2016) on both Teichmueller space and
moduli space via explicit smooth and real-analytic periodic Riemannian sieves, all-genus cusp
escape on every closed connected oriented smooth surface of genus `g >= 1`, exact flat-torus
Teichmueller and vertical-ray moduli distances, bounded-area counterexamples for every
`Lambda > 1`, and matching sharp `(1 / 2) log Lambda` Teichmueller, area-continuity, and
extremal-length characterizations on the two-torus.
-/

namespace Mathoverflow247132

open scoped ContDiff Manifold

/-- The two-dimensional Euclidean model space `R^2` for smooth surfaces. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A smooth Riemannian metric on a smooth surface `S`: a symmetric, positive-definite bilinear
form on each tangent space whose coordinate components in every atlas chart are `C^infty`. -/
structure RiemannianMetric (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  inner : ∀ p : S, TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p →ₗ[ℝ] ℝ
  symm : ∀ p u v, inner p u v = inner p v u
  pos : ∀ p u, u ≠ 0 → 0 < inner p u u
  smooth : ∀ e ∈ atlas Plane S, ∀ i j : Fin 2,
    ContDiffOn ℝ ∞
      (fun x : Plane =>
        inner (e.symm x)
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single i 1))
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single j 1)))
      e.target

/-- A smooth orientation on a smooth surface `S`, given by a smooth nowhere-vanishing alternating
`2`-form on the tangent spaces of `S`. -/
structure Orientation (S : Type) [TopologicalSpace S] [ChartedSpace Plane S] where
  form : ∀ p : S, TangentSpace (𝓡 2) p →ₗ[ℝ] TangentSpace (𝓡 2) p →ₗ[ℝ] ℝ
  alt : ∀ p v, form p v v = 0
  nonvanishing : ∀ p, ∃ u v, form p u v ≠ 0
  smooth : ∀ e ∈ atlas Plane S,
    ContDiffOn ℝ ∞
      (fun x : Plane =>
        form (e.symm x)
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single 0 1))
          (mfderiv (𝓡 2) (𝓡 2) e.symm x (EuclideanSpace.single 1 1)))
      e.target

/-- The Riemannian length `int_0^1 sqrt(g(gamma'(t), gamma'(t))) dt` of a curve `gamma : R -> S`
on `[0, 1]`. -/
noncomputable def curveLength {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g : RiemannianMetric S) (γ : ℝ → S) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    Real.sqrt
      (g.inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))

/-- The intrinsic Riemannian distance `d_g(p, q)` on `S`, defined as the infimum of the `g`-lengths
of smooth curves `gamma : R -> S` with `gamma(0) = p` and `gamma(1) = q`. -/
noncomputable def riemannianDist {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g : RiemannianMetric S) (p q : S) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → S,
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧ L = curveLength g γ}

/-- A smooth diffeomorphism `phi : S -> S` preserves the orientation `ori`. -/
def IsOrientationPreserving {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (ori : Orientation S) (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) : Prop :=
  ∀ p u v, 0 < ori.form p u v →
    0 < ori.form (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p v)

/-- A smooth diffeomorphism `phi : S -> S` lies in the identity component `Diff_0(S)`: there is a
jointly smooth family `H : R -> Diff(S)` with `H(0) = id_S` and `H(1) = phi`. -/
def IsSmoothlyIsotopicToId {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) : Prop :=
  ∃ H : ℝ → Diffeomorph (𝓡 2) (𝓡 2) S S ∞,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => H q.1 q.2) ∧
      H 0 = Diffeomorph.refl (𝓡 2) S ∞ ∧ H 1 = φ

/-- A smooth diffeomorphism `phi : (S, g_1) -> (S, g_2)` is `K`-quasiconformal (`K >= 1`): its
pointwise linear dilatation is at most `K` everywhere on `S`, expressed intrinsically on
`g_1`-orthonormal tangent frames via `||d phi_p u||^2_{g_2} <= K * |det_{g_1, g_2}(d phi_p)|`. -/
def IsQuasiconformal {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g₁ g₂ : RiemannianMetric S) (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (K : ℝ) : Prop :=
  1 ≤ K ∧
    ∀ (p : S) (u v : TangentSpace (𝓡 2) p),
      g₁.inner p u u = 1 → g₁.inner p v v = 1 → g₁.inner p u v = 0 →
        g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p u) ≤
          K * Real.sqrt
            (g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p u) *
              g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) (mfderiv (𝓡 2) (𝓡 2) φ p v) -
              g₂.inner (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u) (mfderiv (𝓡 2) (𝓡 2) φ p v) ^ 2)

/-- The Teichmueller distance `d_T([(S, [g_1], id_S)], [(S, [g_2], id_S)])` between two marked
conformal structures on `(S, ori)`, equal to `(1 / 2) * inf log K` over orientation-preserving
smooth `K`-quasiconformal diffeomorphisms `phi` in `Diff_0^+(S)` isotopic to the identity. -/
noncomputable def teichmullerDist {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (ori : Orientation S) (g₁ g₂ : RiemannianMetric S) : ℝ :=
  (1 / 2) * sInf {r : ℝ | ∃ (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (K : ℝ),
    IsOrientationPreserving ori φ ∧ IsSmoothlyIsotopicToId φ ∧
      IsQuasiconformal g₁ g₂ φ K ∧ r = Real.log K}

/-- The moduli-space distance `d_M([(S, [g_1])], [(S, [g_2])])` between two unmarked conformal
structures on `(S, ori)`, equal to `(1 / 2) * inf log K` over all orientation-preserving smooth
`K`-quasiconformal diffeomorphisms `phi` in `Diff^+(S)`. -/
noncomputable def moduliDist {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (ori : Orientation S) (g₁ g₂ : RiemannianMetric S) : ℝ :=
  (1 / 2) * sInf {r : ℝ | ∃ (φ : Diffeomorph (𝓡 2) (𝓡 2) S S ∞) (K : ℝ),
    IsOrientationPreserving ori φ ∧ IsQuasiconformal g₁ g₂ φ K ∧ r = Real.log K}

/-- Primary question (Teichmueller space): on every closed connected oriented smooth surface `S`,
uniform convergence of the Riemannian distances `d_{g_m} -> d_g` implies convergence of the marked
conformal structures `[(S, [g_m], id_S)] -> [(S, [g], id_S)]` in Teichmueller space. -/
def TeichmullerContinuity : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
    (ori : Orientation S) (g : RiemannianMetric S) (gSeq : ℕ → RiemannianMetric S),
    TendstoUniformly
      (fun m (pq : S × S) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : S × S => riemannianDist g pq.1 pq.2)
      Filter.atTop →
    Filter.Tendsto (fun m => teichmullerDist ori (gSeq m) g) Filter.atTop (nhds 0)

/-- Secondary question (moduli space): on every closed connected oriented smooth surface `S`,
uniform convergence of the Riemannian distances `d_{g_m} -> d_g` implies convergence of the
unmarked conformal structures `[(S, [g_m])] -> [(S, [g])]` in moduli space. -/
def ModuliContinuity : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
    (ori : Orientation S) (g : RiemannianMetric S) (gSeq : ℕ → RiemannianMetric S),
    TendstoUniformly
      (fun m (pq : S × S) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : S × S => riemannianDist g pq.1 pq.2)
      Filter.atTop →
    Filter.Tendsto (fun m => moduliDist ori (gSeq m) g) Filter.atTop (nhds 0)

/-- Two smooth Riemannian metrics on a smooth surface `S` are smoothly conformal if one equals a
smooth strictly positive scalar multiple of the other. -/
def IsConformalMetric {S : Type} [TopologicalSpace S] [ChartedSpace Plane S]
    (g h : RiemannianMetric S) : Prop :=
  ∃ f : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ p, 0 < f p) ∧
    ∀ p u v, h.inner p u v = f p * g.inner p u v

/-- The standard unit circle `R / Z` as a topological additive group. -/
abbrev Circle : Type := ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)

/-- The subgroup of continuous circle-valued maps `S -> R / Z` that lift continuously to `R`
(equivalently, maps null-homotopic to a constant). -/
def nullHomotopicSubgroup (S : Type) [TopologicalSpace S] : AddSubgroup C(S, Circle) where
  carrier := {f | ∃ F : C(S, ℝ), ∀ p, (QuotientAddGroup.mk (F p) : Circle) = f p}
  zero_mem' := ⟨0, fun _ => QuotientAddGroup.mk_zero _⟩
  add_mem' := fun ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ =>
    ⟨F₁ + F₂, fun p => ((QuotientAddGroup.mk_add _ (F₁ p) (F₂ p)).trans
      (congr_arg₂ (· + ·) (h₁ p) (h₂ p)))⟩
  neg_mem' := fun ⟨F, h⟩ =>
    ⟨-F, fun p => (QuotientAddGroup.mk_neg _ (F p)).trans (congr_arg Neg.neg (h p))⟩

/-- The first integral cohomology group `H^1(S; Z)` of a space `S`, realized canonically via
`K(Z, 1) = R / Z` as the group `[S, R / Z]` of homotopy classes of continuous maps `S -> R / Z`. -/
abbrev FirstCohomology (S : Type) [TopologicalSpace S] : Type :=
  C(S, Circle) ⧸ nullHomotopicSubgroup S

/-- The vector `(x, y)` in the Euclidean plane `R^2`. -/
noncomputable abbrev planeVec (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- The standard `Z^2` lattice deck-transformation equivalence relation on `R^2`: `x` and `y` are
equivalent when `x - y = (a, b)` for some integers `a` and `b`. -/
def planeLatticeSetoid : Setoid Plane where
  r x y := ∃ a b : ℤ, x - y = planeVec (a : ℝ) (b : ℝ)
  iseqv :=
    { refl := fun x => ⟨0, 0, (sub_self x).trans (PiLp.ext (
        (Fin.cases (Int.cast_zero (R := ℝ)).symm
          (Fin.cases (Int.cast_zero (R := ℝ)).symm finZeroElim))))⟩
      symm := fun {x y} ⟨a, b, h⟩ => ⟨-a, -b, (neg_sub x y).symm.trans
        ((congr_arg Neg.neg h).trans (PiLp.ext (
          (Fin.cases (Int.cast_neg a).symm
            (Fin.cases (Int.cast_neg b).symm finZeroElim)))))⟩
      trans := fun ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ => ⟨a₁ + a₂, b₁ + b₂,
        (sub_add_sub_cancel _ _ _).symm.trans ((congr_arg₂ (· + ·) h₁ h₂).trans
          (PiLp.ext ( (Fin.cases (Int.cast_add a₁ a₂).symm
            (Fin.cases (Int.cast_add b₁ b₂).symm finZeroElim)))))⟩ }

/-- The standard two-dimensional torus `T^2 = R^2 / Z^2`. -/
abbrev TwoTorus : Type := Quotient planeLatticeSetoid

/-- The universal covering projection `R^2 -> T^2 = R^2 / Z^2`. -/
def torusProj : Plane → TwoTorus := Quotient.mk planeLatticeSetoid

/-- The hyperbolic cosine argument `((re(tau_1) - re(tau_2))^2 + im(tau_1)^2 + im(tau_2)^2) /
(2 * im(tau_1) * im(tau_2))` on the upper half-plane `H = {tau in C : im(tau) > 0}`. -/
noncomputable def hyperbolicArg (τ₁ τ₂ : ℂ) : ℝ :=
  ((τ₁.re - τ₂.re) ^ 2 + τ₁.im ^ 2 + τ₂.im ^ 2) / (2 * τ₁.im * τ₂.im)

/-- The Poincare hyperbolic distance `d_H(tau_1, tau_2) = arcosh(hyperbolicArg tau_1 tau_2)` of
curvature `-1` on the upper half-plane `H`. -/
noncomputable def hyperbolicDist (τ₁ τ₂ : ℂ) : ℝ :=
  Real.log (hyperbolicArg τ₁ τ₂ + Real.sqrt (hyperbolicArg τ₁ τ₂ ^ 2 - 1))

/-- The Riemannian area `int_{[0, 1]^2} sqrt(E * G - F^2) dx dy` of a smooth metric `g` on `T^2`. -/
noncomputable def torusArea [ChartedSpace Plane TwoTorus] (g : RiemannianMetric TwoTorus) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
    let z := planeVec x y
    let u := mfderiv (𝓡 2) (𝓡 2) torusProj z (planeVec 1 0)
    let v := mfderiv (𝓡 2) (𝓡 2) torusProj z (planeVec 0 1)
    Real.sqrt
      (g.inner (torusProj z) u u * g.inner (torusProj z) v v - g.inner (torusProj z) u v ^ 2)

/-- The homological systolic length `sys_g(a, b)` of `(a, b)` in `Z^2 = H_1(T^2; Z)`: the infimum
of `curveLength g (torusProj o sigma)` over smooth curves `sigma : R -> R^2` with
`sigma(1) = sigma(0) + (a, b)`. -/
noncomputable def torusHomologySystole [ChartedSpace Plane TwoTorus]
    (g : RiemannianMetric TwoTorus) (a b : ℤ) : ℝ :=
  sInf {L : ℝ | ∃ σ : ℝ → Plane, ContDiff ℝ ∞ σ ∧
    σ 1 = σ 0 + planeVec (a : ℝ) (b : ℝ) ∧ L = curveLength g (torusProj ∘ σ)}

/-- The Ahlfors-Beurling extremal length `Ext_g(a, b) = sup_{h in [g]} sys_h(a, b)^2 / Area(h)` of
the homology class `(a, b)` in `Z^2` on `(T^2, g)`. -/
noncomputable def torusHomologyExtremalLength [ChartedSpace Plane TwoTorus]
    (g : RiemannianMetric TwoTorus) (a b : ℤ) : ℝ :=
  sSup {R : ℝ | ∃ h : RiemannianMetric TwoTorus, IsConformalMetric g h ∧
    R = torusHomologySystole h a b ^ 2 / torusArea h}

/-- A coordinate chart `e` on `TwoTorus` is the canonical radius-`1 / 4` Euclidean covering chart
centered at `c` in `R^2` when it inverts `torusProj` on `ball c (1 / 4)`. -/
def IsTorusBallChart (c : Plane) (e : OpenPartialHomeomorph TwoTorus Plane) : Prop :=
  e.toFun = Function.invFunOn torusProj (Metric.ball c (1 / 4)) ∧
    e.invFun = torusProj ∧
    e.source = torusProj '' Metric.ball c (1 / 4) ∧
    e.target = Metric.ball c (1 / 4)

/-- A standard smooth geometry on `T^2 = R^2 / Z^2`: the canonical Euclidean covering atlas, a
positive orientation `ori`, and the upper-half-plane family of unit-marked flat metrics `flatMet`
pulling back to `|dx + tau dy|^2`. -/
structure TorusGeometry [ChartedSpace Plane TwoTorus] where
  atlas_spec : atlas Plane TwoTorus = {e | ∃ c : Plane, IsTorusBallChart c e}
  chartAt_spec : ∀ q : TwoTorus, IsTorusBallChart q.out (chartAt Plane q)
  ori : Orientation TwoTorus
  ori_pos : ∀ x : Plane, 0 < ori.form (torusProj x)
    (mfderiv (𝓡 2) (𝓡 2) torusProj x (planeVec 1 0))
    (mfderiv (𝓡 2) (𝓡 2) torusProj x (planeVec 0 1))
  flatMet : ∀ τ : ℂ, 0 < τ.im → RiemannianMetric TwoTorus
  flatMet_pullback : ∀ (τ : ℂ) (hτ : 0 < τ.im) (x w : Plane),
    (flatMet τ hτ).inner (torusProj x) (mfderiv (𝓡 2) (𝓡 2) torusProj x w)
      (mfderiv (𝓡 2) (𝓡 2) torusProj x w) = (w 0 + τ.re * w 1) ^ 2 + (τ.im * w 1) ^ 2

noncomputable section
open Filter Function IsManifold Set intervalIntegral
open LinearMap (map_smul₂ det_toMatrix toMatrix_apply)
open MeasureTheory (volume Measure ae_restrict_of_forall_mem Ioo_ae_eq_Ioc Ico_ae_eq_Ioc
 integral_Ioc_eq_integral_Ioo ofReal_integral_eq_lintegral_ofReal setIntegral_congr_fun
 setIntegral_mono_on lintegral_congr_ae lintegral_const_mul lintegral_iUnion
 lintegral_image_eq_lintegral_abs_det_fderiv_mul lintegral_mono_set
 lintegral_union_le setLIntegral_mono setLIntegral_mono' lintegral_const_mul'
 setLIntegral_congr_fun setLIntegral_prod
 setLIntegral_prod_symm setLIntegral_const setLIntegral_one measure_mono
 volume_preserving_finTwoArrow)
open ENNReal (ofReal toReal_ofReal ofReal_le_ofReal ofReal_ne_top toReal_mul sum_lt_top
 toReal_mono mul_ne_top toReal_nonneg)
open Finset (sum_ite_eq' sum_insert set_biUnion_insert range univ sum_nonneg sum_le_sum
 sum_add_distrib sum_sub_distrib mul_sum
 sum_eq_zero
 sum_range_succ sum_range_zero sum_range_sub sum_congr)
open Metric (ball closedBall sphere mem_ball mem_ball_self mem_closedBall mem_closedBall_self
 isOpen_ball ball_subset_ball ball_subset_closedBall closedBall_subset_ball ball_mem_nhds
 tendstoUniformly_iff isBounded_ball continuousAt_iff)
open Real (cos_sq' sqrt norm_of_nonneg norm_eq_abs le_sqrt_of_sq_le one_lt_exp_iff one_le_exp
 continuous_exp sInf_nonneg pi_le_four exp_neg
 exp_nat_mul
 one_le_sqrt pi_pos sqrt_nonneg sqrt_pos sqrt_sq sqrt_sq_eq_abs sq_sqrt sqrt_le_sqrt sqrt_mul
 sqrt_div sqrt_zero log_pos log_nonneg log_le_log log_mul log_one log_exp exp_pos exp_log exp_add
 exp_zero exp_le_exp exp_lt_exp add_one_le_exp cos_sq_add_sin_sq cos_sq_le_one sin_sq_le_one
 abs_cos_le_one cos_zero sin_zero sin_pi_div_two cos_neg sin_neg continuous_cos continuous_sin
 contDiff_cos hasDerivAt_sin cos_arccos sin_arccos arccos cos sin exp log smoothTransition dist_eq)
open ContinuousLinearMap (coe_comp continuous_det smulRight_apply id_apply)
open QuotientAddGroup (mk_add mk_zero leftRel_apply lift_mk eq_zero_iff mk')
open Complex (I normSq_apply sq_norm continuous_ofReal)
open EuclideanSpace (single proj basisFun)
open Or (inl inr)
open Continuous (prodMk_left prodMk_right)
open Eventually (of_forall)
open Nat (cast_pos pow_le_pow_left cast_nonneg cast_pow cast_add cast_one cast_zero)
open AddSubgroup (zmultiples mem_zmultiples_iff)
open Quotient (inductionOn')
open PiLp (sub_apply)
open Int (one_le_abs induction_on abs_lt_one_iff floor_eq_iff cast_neg cast_natCast floor floor_le
 lt_floor_add_one)
open Matrix (cons_val_zero cons_val_one det_fin_two)
open Fin (sum_univ_two)
open scoped ContDiff Manifold Real Topology
private abbrev K := ℂ
private abbrev cIc := @isClosed_Icc
private abbrev iCp := @isCompact_Icc
private abbrev cAF := @continuousAt_fst
private abbrev iMC := @inv_mul_cancel₀
private abbrev mSN := @mem_sphere_zero_iff_norm
private abbrev fEI := @floor_eq_iff
private abbrev dId := @hasDerivAt_id
private abbrev dC0 := @hasDerivAt_const
private abbrev cCA := @ContinuousLinearMap.comp_apply
private abbrev cAS := @continuousAt_snd
private abbrev z01 : (0 : ℝ) ≤ 1 := zero_le_one
private abbrev z1p : (0 : ℝ) < 1 := zero_lt_one
private abbrev iIc := @intervalIntegrable_const
private abbrev iMo := @integral_mono_on
private abbrev iCg := @integral_congr
private abbrev qRp := @Quotient.exists_rep
private abbrev qSd := @Quotient.sound
private abbrev mCS := @mem_chart_source
private abbrev cMA := @chart_mem_atlas
private abbrev ca0 := @continuousAt_const
private abbrev lSA := @LinearMap.smul_apply
private abbrev lAA := @LinearMap.add_apply
private abbrev rDE := Real.dist_eq
private abbrev pSA := @PiLp.sub_apply
private abbrev pMA := @PiLp.smul_apply
private abbrev oMp := @Metric.isOpen_iff
private abbrev iOB := @isOpen_ball
private abbrev I1 := 𝓘(ℝ, ℝ)
private abbrev I2 := 𝓡 2
private abbrev eSg := @single
private abbrev cAp := @ContinuousLinearMap.apply
private abbrev cId := @ContinuousLinearMap.id
private abbrev qMk := @QuotientAddGroup.mk
private abbrev qLf := @Quotient.lift
private abbrev cPI := @continuous_parametric_intervalIntegral_of_continuous'
private abbrev iFL := @integral_eq_sub_of_hasDerivAt_of_le
private abbrev iFt := @integral_eq_sub_of_hasDerivAt
private abbrev iAj := @integral_add_adjacent_intervals
private abbrev cMx := @contMDiffAt_of_mem_maximalAtlas
private abbrev cSM := @contMDiffAt_symm_of_mem_maximalAtlas
private abbrev sMA := @subset_maximalAtlas
private abbrev cc0 := @continuous_const
private abbrev ci0 := @continuous_id
private abbrev cf1 := @continuous_fst
private abbrev cf2 := @continuous_snd
private abbrev csv := @continuous_subtype_val
private abbrev cqm := @continuous_quot_mk
private abbrev cql := @continuous_quot_lift
private abbrev csw := @continuous_swap
private abbrev cd0 := @contDiff_const
private abbrev cdi := @contDiff_id
private abbrev cd1 := @contDiff_fst
private abbrev cd2 := @contDiff_snd
private abbrev mlL := @mul_le_mul_of_nonneg_left
private abbrev mlR := @mul_le_mul_of_nonneg_right
private abbrev dlR := @div_le_div_of_nonneg_right
private abbrev lLe := @lt_of_lt_of_le
private abbrev lAd := @le_of_forall_pos_lt_add
private abbrev sqN := @sq_nonneg
private abbrev mlN := @mul_nonneg
private abbrev dvN := @div_nonneg
private abbrev srN := sqrt_nonneg
private abbrev srL := @sqrt_le_sqrt
private abbrev tcN := @tendsto_const_nhds
private abbrev evM := @eventually_of_mem
private abbrev mBS := @mem_ball_self
private abbrev bSB := @ball_subset_ball
private abbrev bNh := @ball_mem_nhds
private abbrev cBl := @closedBall
private abbrev cAg := @congr_arg
private abbrev cA2 := @congr_arg₂
private abbrev cFn := @congr_fun
private abbrev mIo := @measurableSet_Ioo
private abbrev sIC := @setIntegral_congr_fun
private abbrev eLC := @exists_lt_of_csInf_lt
private abbrev TpS := TopologicalSpace
private abbrev ChS := @ChartedSpace
private abbrev CpS := @CompactSpace
private abbrev CnS := @ConnectedSpace
private abbrev OPH := @OpenPartialHomeomorph
private abbrev TSp := @TangentSpace
private abbrev Dif := @Diffeomorph
private abbrev dFL := @DFunLike.congr_fun
private abbrev iNn := @integral_nonneg
private abbrev iLe := @integral_of_le
private abbrev mSp := @MeasurableSet
private abbrev nNg := @norm_nonneg
private abbrev aNn := @abs_nonneg
private abbrev iCl := @integral_const_mul
private abbrev iIo := @integral_Ioc_eq_integral_Ioo
private abbrev iHD := @integral_hasDerivAt_right
private abbrev lLN := @lt_of_le_of_ne
private abbrev cFS := @continuousOn_finsetSum
private abbrev iCB := @isCompact_closedBall
private abbrev mCB := @mem_closedBall_self
private abbrev cBB := @closedBall_subset_ball
private abbrev bCB := @ball_subset_closedBall
private abbrev tAN := @tendsto_add_atTop_nat
private abbrev cMO := @contMDiffOn_symm_of_mem_maximalAtlas
private abbrev cMM := @chart_mem_maximalAtlas
private abbrev dRf := @Diffeomorph.refl
private abbrev sEx := @Subtype.ext
private abbrev cSMk := @Continuous.subtype_mk
private abbrev lIm := @lintegral_image_eq_lintegral_abs_det_fderiv_mul
private abbrev oRI := @ofReal_integral_eq_lintegral_ofReal
private abbrev eFA := @of_forall
private abbrev dEq := @dist_eq_norm
private abbrev aSC := @abs_sub_comm
private abbrev E2 := Plane
private abbrev e2 := planeVec
private abbrev qB := RiemannianMetric
private abbrev vb := Orientation
private abbrev xD {S : Type} [TpS S] [ChS E2 S] := @curveLength S _ _
private abbrev ql {S : Type} [TpS S] [ChS E2 S] := @riemannianDist S _ _
private abbrev zO {S : Type} [TpS S] [ChS E2 S] := @IsOrientationPreserving S _ _
private abbrev x0 {S : Type} [TpS S] [ChS E2 S] := @IsSmoothlyIsotopicToId S _ _
private abbrev kN {S : Type} [TpS S] [ChS E2 S] := @IsQuasiconformal S _ _
private abbrev ze {S : Type} [TpS S] [ChS E2 S] := @teichmullerDist S _ _
private abbrev zr {S : Type} [TpS S] [ChS E2 S] := @moduliDist S _ _
private abbrev z6 := hyperbolicArg
private abbrev xJ := hyperbolicDist
private abbrev vE := Circle
private abbrev jg := FirstCohomology
private abbrev k3 := planeLatticeSetoid
private abbrev qr := TwoTorus
private abbrev qd := torusProj
private abbrev nMR := Nat.le_max_right
private abbrev nHS := @nullHomotopicSubgroup
private abbrev pEx := @Prod.ext
private abbrev rCS := @Measure.restrict_congr_set
private abbrev nSy := @Ne.symm
private abbrev cAt := @ContinuousAt.comp
private abbrev eCS := @Exists.choose_spec
private abbrev qEq := @QuotientAddGroup.eq
private lemma wc (x y : ℝ) : (e2 x y) 0 = x := rfl
private lemma w9 (x y : ℝ) : (e2 x y) 1 = y := rfl
private lemma qf {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
 ext i;fin_cases i<;>assumption
private lemma vd (x : ℝ) (k : ℤ) : round (x + (k : ℝ)) = round x + k := by
 rw[round_eq,round_eq];have h:x+(k:ℝ)+1/2=(x+1/2)+(k:ℝ):=by ring
 rw[h,Int.floor_add_intCast]
private lemma qs {x : ℝ} {k : ℤ} (h : |x - (k : ℝ)| < 1 / 2) :
 round x=k:=by
 rw[round_eq,fEI];obtain⟨h1,h2⟩:=abs_lt.mp h;exact⟨by linarith,by linarith⟩
private lemma q3 {α : Type*} [TpS α] {f g : α → ℝ}
 (hf : Continuous f) (b : Continuous g) : Continuous (fun a => e2 (f a) (g a)) := by
 have heq:(fun a=>e2 (f a) (g a))=fun a=>f a•e2 1 0+g a•e2 0 1 :=
  funext fun a=>qf (by simp) (by simp)
 rw[heq];exact(hf.smul cc0).add (b.smul cc0)
private lemma qN (i : Fin 2) : Continuous (fun x : E2 => x i) := (proj i:E2 →L[ℝ] ℝ).continuous
private def xV : ℝ →+ vE := mk' (zmultiples (1 : ℝ))
private lemma zb {s t : ℝ} : xV s = xV t ↔ ∃ k : ℤ, s - t = (k : ℝ) := by
 change qMk s=qMk t↔_;rw[qEq,mem_zmultiples_iff]
 exact⟨fun⟨k,a⟩=>⟨-k,by simp only[zsmul_eq_mul,mul_one] at a;push_cast;linarith⟩,
  fun⟨k,a⟩=>⟨-k,by simp only[zsmul_eq_mul,mul_one];push_cast;linarith⟩⟩
private lemma ws (s : ℝ) (k : ℤ) : xV (s + (k : ℝ)) = xV s := zb.mpr ⟨k,by ring⟩
private lemma wy (k : ℤ) : xV (k : ℝ) = 0 := by simpa using ws 0 k
private lemma v9 : Continuous xV := cqm
private lemma jR : IsOpenMap xV := QuotientAddGroup.isOpenMap_coe
private def kJ (f : ℝ) (z : vE) : ℝ :=
 Quotient.liftOn' z (fun s=>s-(round (s-f):ℤ)) fun a b c=>by
  rw[leftRel_apply,mem_zmultiples_iff] at c
  obtain⟨k,g⟩:=c;simp only[zsmul_eq_mul,mul_one] at g
  rw[show b=a+(k:ℝ) by linarith,show a+(k:ℝ)-f=(a-f)+(k:ℝ) by ring,
   vd]
  push_cast;ring
private lemma kI (a : ℝ) (z : vE) : xV (kJ a z) = z :=
 inductionOn' z fun s=>zb.mpr ⟨-round (s-a),by
  change s-(round (s-a):ℝ)-s=_;push_cast;ring⟩
private lemma w5 {a s : ℝ} (b : |s - a| < 1 / 2) : kJ a (xV s) = s := by
 change s-(round (s-a):ℤ)=s;rw[qs (k:=0) (by simpa using b)];simp
private def jm (a : ℝ) : Set vE := xV '' Ioo (a - 1 / 2) (a + 1 / 2)
private lemma zX (a : ℝ) : IsOpen (jm a) := jR _ isOpen_Ioo
private lemma x2 (a : ℝ) : xV a ∈ jm a := ⟨a,⟨by linarith,by linarith⟩,rfl⟩
private lemma xE (c : ℝ) : ContinuousOn (kJ c) (jm c) := by
 refine(zX c).continuousOn_iff.mpr fun z ⟨s,l,a⟩ =>continuousAt_def.mpr fun V m=>?_
 have heq:kJ c z=s:=a▸w5 (abs_lt.mpr ⟨by linarith[l.1],by linarith[l.2]⟩)
 obtain⟨W_,k,h,g⟩:=_root_.mem_nhds_iff.mp (heq▸m)
 refine mem_of_superset ((jR _ (h.inter isOpen_Ioo)).mem_nhds ⟨s,⟨g,l⟩,a⟩) ?_
 rintro _ ⟨u,⟨f,b⟩,rfl⟩;change kJ c (xV u)∈V
 rw[w5 (abs_lt.mpr ⟨by linarith[b.1],by linarith[b.2]⟩)];exact k f
private lemma wr {X : Type*} [TpS X] {A : Set X}
 (hA : IsPreconnected A) {g f : X → ℝ} (h1 : ContinuousOn g A) (h2 : ContinuousOn f A)
 (heq : ∀ x ∈ A, xV (g x) = xV (f x)) {l : X} (m : l ∈ A) {x : X} (hx : x ∈ A) :
 g x-f x=g l-f l:=by
 have n:∀ y∈A,∃ k:ℤ,g y-f y=(k:ℝ):=fun y z=>zb.mp (heq y z);obtain⟨c,p⟩:=n l m
 have hI:∀{y},y∈A→(g y-f y∈Ioo ((c:ℝ)-1/2) ((c:ℝ)+1/2) ↔g y-f y=(c:ℝ)):=fun z=>by
  obtain⟨k,G⟩:=n _ z;rw[G];refine⟨fun⟨a,b⟩=>cAg Int.cast ?_,fun h=>⟨by linarith,by linarith⟩⟩
  have a':c-1<k:=by exact_mod_cast (by linarith:(c-1:ℝ)<k)
  have b':k<c+1:=by exact_mod_cast (by linarith:(k:ℝ)<c+1)
  omega
 obtain⟨U,Y,r⟩:=continuousOn_iff'.mp (h1.sub h2) _ (isOpen_Ioo (a:=(c:ℝ)-1/2) (b:=(c:ℝ)+1/2))
 obtain⟨V,S,q⟩:=continuousOn_iff'.mp (h1.sub h2) _ (cIc (a:=(c:ℝ)-1/2)
  (b:=(c:ℝ)+1/2)).isOpen_compl
 by_contra Q
 have P:l∈U:=((Set.ext_iff.mp r l).mp ⟨(hI m).mpr p,m⟩).1
 have O:x∈V:=((Set.ext_iff.mp q x).mp ⟨fun s=>Q (by
  rw[p];obtain⟨k,G⟩:=n x hx;change g x-f x∈Icc _ _ at s;rw[G] at s ⊢;congr 1
  have a':c-1<k:=by exact_mod_cast (by linarith[s.1]:(c-1:ℝ)<k)
  have b':k<c+1:=by exact_mod_cast (by linarith[s.2]:(k:ℝ)<c+1)
  omega),hx⟩).1
 obtain⟨y,B,N,M⟩:=hA U V Y S (fun y z=>by
  by_cases h:g y-f y=(c:ℝ)
  · exact inl ((Set.ext_iff.mp r y).mp ⟨(hI z).mpr h,z⟩).1
  · exact inr ((Set.ext_iff.mp q y).mp ⟨fun s=>h (by
     obtain⟨k,G⟩:=n y z;change g y-f y∈Icc _ _ at s;rw[G] at s ⊢;congr 1
     have a':c-1<k:=by exact_mod_cast (by linarith[s.1]:(c-1:ℝ)<k)
     have b':k<c+1:=by exact_mod_cast (by linarith[s.2]:(k:ℝ)<c+1)
     omega),z⟩).1) ⟨l,m,P⟩ ⟨x,hx,O⟩
 have F:y∈U ∩ A:=⟨N,B⟩;rw[←r] at F;have E:y∈V ∩ A:=⟨M,B⟩;rw[←q] at E
 exact E.1 (Ioo_subset_Icc_self F.1)
private lemma wZ {G : ℝ → vE} (O : ContinuousOn G (Icc 0 1)) : ∃ N:ℕ,0<N∧∀ j<N,∃ r:ℝ,
  ∀ t∈Icc ((j:ℝ)/N) (((j+1:ℕ):ℝ)/N),G t∈jm r:=by
 have y:∀ t∈Icc (0:ℝ) 1,∃ a>0,∃ r:ℝ,∀ s∈Icc (0:ℝ) 1,|s-t| < 2*a→G s∈jm r:=fun t m=>by
  obtain⟨r,X⟩:=qRp (G t);obtain⟨U,V,h⟩:=continuousOn_iff'.mp O _ (zX r)
  have P:t∈U:=((Set.ext_iff.mp h t).mp ⟨show G t∈jm r from X▸x2 r,m⟩).1
  obtain⟨ε,hε,hB⟩:=oMp.mp V t P
  refine⟨ε/2,half_pos hε,r,fun s n hst=>((Set.ext_iff.mp h s).mpr ⟨hB ?_,n⟩).1⟩
  rw[mem_ball,rDE];linarith
 choose a hδ r X using fun t:Icc (0:ℝ) 1=>y t.1 t.2
 obtain⟨F,hF⟩:=iCp.elim_nhds_subcover' (fun t m=>Ioo (t-a ⟨t,m⟩) (t+a ⟨t,m⟩))
  fun t m=>isOpen_Ioo.mem_nhds ⟨by linarith[hδ ⟨t,m⟩],by linarith[hδ ⟨t,m⟩]⟩
 obtain⟨t1,l,_⟩:=mem_iUnion₂.mp (hF (left_mem_Icc.mpr z01))
 obtain⟨M,htm,q⟩:=F.exists_min_image a ⟨t1,l⟩;have f:0<a M:=hδ M;obtain⟨N,hN⟩:=exists_nat_gt (1/a M)
 have E:0<N:=Nat.pos_of_ne_zero fun h0=>by rw[h0,cast_zero] at hN;linarith[one_div_pos.mpr f]
 have c:(0:ℝ)<N:=cast_pos.mpr E;have b:1/(N:ℝ)<a M:=(one_div_lt c f).mpr hN;refine⟨N,E,fun j Y=>?_⟩
 have B:(j:ℝ)/N∈Icc (0:ℝ) 1 :=⟨dvN j.cast_nonneg c.le,(div_le_one c).mpr (by exact_mod_cast Y.le)⟩
 obtain⟨k,p,g⟩:=mem_iUnion₂.mp (hF B);have z:a M≤a k:=q k p
 have x:((j+1:ℕ):ℝ)/N-(j:ℝ)/N=1/N:=by push_cast;ring
 have S:k.1-a k<(j:ℝ)/N:=g.1;have Q:(j:ℝ)/N<k.1+a k:=g.2
 exact⟨r k,fun s n=>X k s ⟨B.1.trans n.1,n.2.trans ((div_le_one c).mpr (by exact_mod_cast Y))⟩
  (abs_lt.mpr ⟨by
   linarith[n.1,S,b,z],
   by linarith[n.2,x,Q,b,z]⟩)⟩
private lemma wg {x : ℝ → vE} (B : ContinuousOn x (Icc 0 1)) {s₀ : ℝ} (p : xV s₀ = x 0) :
 ∃ Γ:ℝ→ℝ,ContinuousOn Γ (Icc 0 1)∧Γ 0=s₀∧∀ t∈Icc (0:ℝ) 1,xV (Γ t)=x t:=by
 obtain⟨N,M,z⟩:=wZ B;have g:(0:ℝ)<N:=cast_pos.mpr M
 have q:∀ k≤N,∃ Γ:ℝ→ℝ,ContinuousOn Γ (Icc 0 ((k:ℝ)/N))∧Γ 0=s₀ ∧
  ∀ t∈Icc (0:ℝ) ((k:ℝ)/N),xV (Γ t)=x t:=by
  intro k;induction k with
  | zero =>
    exact fun _=>⟨fun _=>s₀,continuousOn_const,rfl,fun t y=>by
     rw[show t=0 by simpa using y];exact p⟩
  | succ k V =>
    intro Q;obtain⟨c,m,n,l⟩:=V (Nat.le_of_succ_le Q);obtain⟨r,X⟩:=z k (Nat.lt_of_succ_le Q)
    set a:ℝ:=(k:ℝ)/N;set b:ℝ:=((k+1:ℕ):ℝ)/N;have s:0≤a:=dvN k.cast_nonneg g.le
    have U:a≤b:=dlR (by exact_mod_cast k.le_succ) g.le
    have G:b≤1:=(div_le_one g).mpr (by exact_mod_cast Q)
    let L:ℝ→ℝ:=fun t=>kJ r (x t)+(c a-kJ r (x a));have O:ContinuousOn L (Icc a b) :=
     ((xE r).comp (B.mono (Icc_subset_Icc s G)) X).add continuousOn_const
    have P:xV (c a-kJ r (x a))=0:=by rw[map_sub,l a ⟨s,le_rfl⟩,kI,sub_self]
    classical
    refine⟨(Iic a).piecewise c L,?_,by rw[piecewise_eq_of_mem (Iic a) c L s,n],fun t y=>?_⟩
    · refine ContinuousOn.piecewise (fun t ⟨_,E⟩=>?_)
       (m.mono fun t ⟨y,f⟩=>⟨y.1,(closure_Iic (a:=a)).subset f⟩)
       (O.mono fun t ⟨y,F⟩=>⟨(closure_Ioi (a:=a)).subset (by rwa[compl_Iic] at F),y.2⟩)
      rw[frontier_Iic,mem_singleton_iff] at E;subst E;dsimp only[L];ring
    · by_cases f:t≤a
      · rw[piecewise_eq_of_mem (Iic a) c L f];exact l t ⟨y.1,f⟩
      · rw[piecewise_eq_of_notMem (Iic a) c L f];dsimp only[L];rw[map_add,kI,P,add_zero]
 obtain⟨Γ,S,Y,h⟩:=q N le_rfl;rw[div_self g.ne'] at S h;exact⟨Γ,S,Y,h⟩
private def qx (α : ℝ → vE) : ℝ := by
 classical exact if h:∃ Γ:ℝ→ℝ,ContinuousOn Γ (Icc 0 1)∧∀ t∈Icc (0:ℝ) 1,xV (Γ t)=α t
  then h.choose 1-h.choose 0 else 0
private lemma zZ {α : ℝ → vE} {Γ : ℝ → ℝ} (b : ContinuousOn Γ (Icc 0 1))
 (h : ∀ t ∈ Icc (0 : ℝ) 1, xV (Γ t) = α t) : qx α = Γ 1 - Γ 0 := by
 have a:∃ G:ℝ→ℝ,ContinuousOn G (Icc 0 1)∧∀ t∈Icc (0:ℝ) 1,xV (G t)=α t :=⟨Γ,b,h⟩
 unfold qx;rw[dif_pos a];have hd:=wr isPreconnected_Icc a.choose_spec.1 b
  (fun t c=>(a.choose_spec.2 t c).trans (h t c).symm)
  (⟨le_rfl,z01⟩:(0:ℝ)∈Icc 0 1) (⟨z01,le_rfl⟩:(1:ℝ)∈Icc 0 1)
 linarith
private lemma zw {α : ℝ → vE} (b : ContinuousOn α (Icc 0 1)) :
 ∃ Γ:ℝ→ℝ,ContinuousOn Γ (Icc 0 1)∧(∀ t∈Icc (0:ℝ) 1,xV (Γ t)=α t) ∧qx α=Γ 1-Γ 0:=by
 obtain⟨c,a⟩:=qRp (α 0);obtain⟨Γ,f,_,h⟩:=wg b a;exact⟨Γ,f,h,zZ f h⟩
private lemma xN (z : vE) : qx (fun _ => z) = 0 := by
 obtain⟨s,rfl⟩:=qRp z;exact(zZ (Γ:=fun _=>s) continuousOn_const fun _ _=>rfl).trans (sub_self s)
private lemma vl {c f : ℝ → vE} (a : ContinuousOn c (Icc 0 1))
 (h : ∀ t ∈ Icc (0 : ℝ) 1, c t = f t) : qx c = qx f := by
 obtain⟨Γ,k,b,hd⟩:=zw a;exact hd.trans (zZ k fun t g=>(b t g).trans (h t g)).symm
private lemma yb {n m : ℝ → vE} (l : ContinuousOn n (Icc 0 1))
 (k : ContinuousOn m (Icc 0 1)) : qx (fun t => n t + m t) = qx n + qx m := by
 obtain⟨h,b,h₁,f⟩:=zw l;obtain⟨g,a,h₂,c⟩:=zw k
 refine(zZ (Γ:=fun t=>h t+g t) (b.add a) fun t p=>by
  rw[map_add,h₁ t p,h₂ t p]).trans ?_;rw[f,c];ring
private lemma ya {α : ℝ → vE} (b : ContinuousOn α (Icc 0 1)) :
 qx (fun t=>α (1-t)) = -qx α:=by
 obtain⟨Γ,f,h,d⟩:=zw b
 have c:MapsTo (fun t:ℝ=>1-t) (Icc 0 1) (Icc 0 1) :=fun t a=>⟨by linarith[a.2],by linarith[a.1]⟩
 refine(zZ (Γ:=fun t=>Γ (1-t)) (f.comp (cc0.sub ci0).continuousOn c)
  fun t a=>h _ (c a)).trans ?_;rw[d];simp only[sub_self,sub_zero];ring
private lemma kh {a : ℝ → vE} (b : ContinuousOn a (Icc 0 1)) (c : a 1 = a 0) :
 ∃ k:ℤ,qx a=(k:ℝ):=by
 obtain⟨Γ,_,h,d⟩:=zw b
 rw[d];exact zb.mp ((h 1 ⟨z01,le_rfl⟩).trans (c.trans (h 0 ⟨le_rfl,z01⟩).symm))
private def zn (α : ℝ → vE) (a b : ℝ) : ℝ := qx (fun t=>α ((1-t)*a+t*b))
private lemma vc {a b t : ℝ} (c : t ∈ Icc (0 : ℝ) 1) :
 (1-t)*a+t*b∈uIcc a b:=by
 rcases le_total a b with h | h
 · rw[uIcc_of_le h];exact⟨by
    have:=mlN c.1 (sub_nonneg.mpr h);linarith,
    by have:=mlN (sub_nonneg.mpr c.2) (sub_nonneg.mpr h);linarith⟩
 · rw[uIcc_of_ge h];exact⟨by
    have:=mlN (sub_nonneg.mpr c.2) (sub_nonneg.mpr h);linarith,
    by have:=mlN c.1 (sub_nonneg.mpr h);linarith⟩
private lemma wS (b : ℝ → vE) (a : ℝ) : zn b a a = 0 :=
 (cAg qx (funext fun _=>cAg b (by ring))).trans (xN (b a))
private lemma k1 (a : ℝ → vE) : zn a 0 1 = qx a := by unfold zn;congr 1;ext t;simp
private lemma jI {k : ℝ → vE} {c : ℝ → ℝ} {a b : ℝ} (f : ContinuousOn c (uIcc a b))
 (h : ∀ s ∈ uIcc a b, xV (c s) = k s) : zn k a b = c b - c a := by
 have l:Continuous (fun t:ℝ=>(1-t)*a+t*b) :=((cc0.sub ci0).mul cc0).add
   (ci0.mul cc0)
 refine(zZ (f.comp l.continuousOn fun _ g=>vc g) fun _ g=>h _ (vc g)).trans ?_;simp
private lemma w3 {α : ℝ → vE} {a b : ℝ} (c : ContinuousOn α (uIcc a b)) :
 zn α b a = -zn α a b:=by
 have h:Continuous (fun t:ℝ=>(1-t)*a+t*b) :=((cc0.sub ci0).mul cc0).add
   (ci0.mul cc0)
 have g:=ya (α:=fun t=>α ((1-t)*a+t*b)) (c.comp h.continuousOn fun _ f=>vc f)
 unfold zn;rw[←g];congr 1;ext t;congr 1;ring
private lemma xA {n : ℝ → vE} {a b c : ℝ} (k : a ≤ b) (h : b ≤ c)
 (x : ContinuousOn n (Icc a c)) : zn n a b + zn n b c = zn n a c := by
 by_cases hac:a=c
 · have h1:b=a:=by linarith
   subst hac h1;simp[wS]
 have l:a<c:=lLN (k.trans h) hac
 have E:Continuous (fun t:ℝ=>(1-t)*a+t*c) :=((cc0.sub ci0).mul cc0).add
   (ci0.mul cc0)
 obtain⟨z,p,y,hd⟩:=zw (x.comp E.continuousOn fun t B=>by
  have:=vc (a:=a) (b:=c) B;rwa[uIcc_of_le l.le] at this)
 let G:ℝ→ℝ:=fun s=>z ((s-a)/(c-a));have g:0<c-a:=sub_pos.mpr l
 have q:MapsTo (fun s:ℝ=>(s-a)/(c-a)) (Icc a c) (Icc 0 1) :=fun s f=>⟨dvN (sub_nonneg.mpr f.1) g.le,
   (div_le_one g).mpr (by linarith[f.2])⟩
 have r:ContinuousOn G (Icc a c) :=p.comp ((ci0.sub cc0).div_const _).continuousOn q
 have m:∀ s∈Icc a c,xV (G s)=n s:=fun s f=>by
  refine(y _ (q f)).trans (cAg n ?_)
  field_simp[g.ne'];ring
 rw[jI (r.mono (by rw[uIcc_of_le k];exact Icc_subset_Icc_right h))
  (fun s f=>m s (by rw[uIcc_of_le k] at f;exact⟨f.1,f.2.trans h⟩)),
  jI (r.mono (by rw[uIcc_of_le h];exact Icc_subset_Icc_left k))
   (fun s f=>m s (by rw[uIcc_of_le h] at f;exact⟨k.trans f.1,f.2⟩)),
  jI (by rwa[uIcc_of_le l.le]) (fun s f=>m s (by rwa[uIcc_of_le l.le] at f))]
 ring
private lemma wf {α : ℝ → vE} (c : ContinuousOn α (Icc 0 1)) {N : ℕ} (h : 0 < N) :
 (∑ i∈range N,zn α ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N))=qx α:=by
 have a:(0:ℝ)<N:=cast_pos.mpr h
 have b:∀ k≤N,(∑ i∈range k,zn α ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N))=zn α 0 ((k:ℝ)/N):=by
  intro k;induction k with
  | zero=>intro _;simp[wS]
  | succ k g =>
    intro f;rw[sum_range_succ,g (Nat.le_of_succ_le f)]
    exact xA (dvN k.cast_nonneg a.le) (dlR (by exact_mod_cast k.le_succ) a.le)
     (c.mono (Icc_subset_Icc_right ((div_le_one a).mpr (by exact_mod_cast f))))
 rw[b N le_rfl,div_self a.ne',k1]
private lemma xT {H : ℝ × ℝ → vE} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1)) :
 qx (fun t=>H (0,t))+qx (fun s=>H (s,1)) =qx (fun s=>H (s,0))+qx (fun t=>H (1,t)):=by
 let K_:Set (ℝ×ℝ):=Icc 0 1×ˢIcc 0 1
 have ag:∀ q∈K_,∃ k>0,∃ r:ℝ,∀ p∈K_,|p.1-q.1| < 2*k→|p.2-q.2| < 2*k→H p∈jm r:=fun q m=>by
  obtain⟨r,hr⟩:=qRp (H q);obtain⟨U,ao,V⟩:=continuousOn_iff'.mp hH _ (zX r)
  obtain⟨ε,hε,hB⟩:=oMp.mp ao q
   ((Set.ext_iff.mp V q).mp ⟨show H q∈jm r from hr▸x2 r,m⟩).1
  refine⟨ε/2,half_pos hε,r,fun p hp h1 h2=>((Set.ext_iff.mp V p).mpr ⟨hB ?_,hp⟩).1⟩
  rw[mem_ball,Prod.dist_eq];exact max_lt (by rw[rDE];linarith)
   (by rw[rDE];linarith)
 choose k hδ r hr using fun q:K_=>ag q.1 q.2
 obtain⟨F,hF⟩:=(iCp.prod iCp).elim_nhds_subcover'
  (fun q m=>Ioo (q.1-k ⟨q,m⟩) (q.1+k ⟨q,m⟩) ×ˢ Ioo (q.2-k ⟨q,m⟩) (q.2+k ⟨q,m⟩))
  fun q m=>(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith[hδ ⟨q,m⟩],by linarith[hδ ⟨q,m⟩]⟩,
    ⟨by linarith[hδ ⟨q,m⟩],by linarith[hδ ⟨q,m⟩]⟩⟩
 have ap:((0:ℝ),(0:ℝ))∈K_:=⟨⟨le_rfl,z01⟩,⟨le_rfl,z01⟩⟩
 obtain⟨ac,aa,_⟩:=mem_iUnion₂.mp (hF ap);obtain⟨qm,hqm,ae⟩:=F.exists_min_image k ⟨ac,aa⟩
 have S:0<k qm:=hδ qm;obtain⟨N,hN⟩:=exists_nat_gt (1/k qm)
 have l:0<N:=Nat.pos_of_ne_zero fun h0=>by rw[h0,cast_zero] at hN;linarith[one_div_pos.mpr S]
 have h:(0:ℝ)<N:=cast_pos.mpr l;have g:1/(N:ℝ)<k qm:=(one_div_lt h S).mpr hN
 let f:ℕ→ℕ→ℝ:=fun i j =>zn (fun s=>H (s,(j:ℝ)/N)) ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N)
 let c:ℕ→ℕ→ℝ:=fun i j =>zn (fun t=>H ((i:ℝ)/N,t)) ((j:ℝ)/N) (((j+1:ℕ):ℝ)/N)
 have ab:∀ i∈range N,∀ j∈range N,c i j+f i (j+1)-(f i j+c (i+1) j)=0:=by
  intro i Q j hj;rw[Finset.mem_range] at Q hj;set a:=(i:ℝ)/N;set z:=((i+1:ℕ):ℝ)/N
  set b:=(j:ℝ)/N;set n:=((j+1:ℕ):ℝ)/N;have hS:Icc a z×ˢIcc b n⊆K_:=Set.prod_mono
   (Icc_subset_Icc (dvN i.cast_nonneg h.le) ((div_le_one h).mpr (by exact_mod_cast Q)))
   (Icc_subset_Icc (dvN j.cast_nonneg h.le) ((div_le_one h).mpr (by exact_mod_cast hj)))
  have P:a≤z:=dlR (by exact_mod_cast i.le_succ) h.le
  have O:b≤n:=dlR (by exact_mod_cast j.le_succ) h.le
  have ah:(a,b)∈Icc a z×ˢIcc b n:=⟨⟨le_rfl,P⟩,⟨le_rfl,O⟩⟩
  obtain⟨q,al,E⟩:=mem_iUnion₂.mp (hF (hS ah));have M:k qm≤k q:=ae q al
  have an:z-a=1/N:=by dsimp only[a,z];push_cast;ring
  have am:n-b=1/N:=by dsimp only[b,n];push_cast;ring
  have Q:q.1.1-k q<a∧a<q.1.1+k q∧q.1.2-k q<b∧b<q.1.2+k q :=⟨E.1.1,E.1.2,E.2.1,E.2.2⟩
  have af:∀ p∈Icc a z×ˢIcc b n,H p∈jm (r q):=fun p hp =>hr q p (hS hp) (abs_lt.mpr ⟨by
     linarith[hp.1.1,Q.1,g,M],
     by linarith[hp.1.2,an,Q.2.1,g,M]⟩)
    (abs_lt.mpr ⟨by
     linarith[hp.2.1,Q.2.2.1,g,M],
     by linarith[hp.2.2,am,Q.2.2.2,g,M]⟩)
  let G:ℝ×ℝ→ℝ:=fun p=>kJ (r q) (H p)
  have ai:ContinuousOn G (Icc a z×ˢIcc b n) :=(xE (r q)).comp (hH.mono hS) af
  have aj:∀ x∈Icc a z,zn (fun t=>H (x,t)) b n=G (x,n)-G (x,b) :=
   fun x hx=>jI (ai.comp (cc0.prodMk ci0).continuousOn
    fun t ht=>⟨hx,by rwa[uIcc_of_le O] at ht⟩)
    fun t ht=>kI _ _
  have ak:∀ y∈Icc b n,zn (fun s=>H (s,y)) a z=G (z,y)-G (a,y) :=
   fun y hy=>jI (ai.comp (ci0.prodMk cc0).continuousOn
    fun s hs=>⟨by rwa[uIcc_of_le P] at hs,hy⟩)
    fun s hs=>kI _ _
  dsimp only[c,f];rw[aj a ⟨le_rfl,P⟩,aj z ⟨P,le_rfl⟩,ak b ⟨le_rfl,O⟩,ak n ⟨O,le_rfl⟩];ring
 have ad:(∑ i∈range N,∑ j∈range N,(c i j+f i (j+1)-(f i j+c (i+1) j)))=0 :=
  sum_eq_zero fun i Q=>sum_eq_zero fun j hj=>ab i Q j hj
 have Y:∀ i∈range N,(∑ j∈range N,(f i (j+1)-f i j))=f i N-f i 0 :=
  fun i _=>sum_range_sub (fun j=>f i j) N
 have X:∀ j∈range N,(∑ i∈range N,(c (i+1) j-c i j))=c N j-c 0 j :=
  fun j _=>sum_range_sub (fun i=>c i j) N
 have h1:(∑ i∈range N,∑ j∈range N,(f i (j+1)-f i j)) =(∑ i∈range N,f i N)-∑ i∈range N,f i 0:=by
  rw[sum_congr rfl Y,sum_sub_distrib]
 have h2:(∑ i∈range N,∑ j∈range N,(c i j-c (i+1) j)) =(∑ j∈range N,c 0 j)-∑ j∈range N,c N j:=by
  rw[Finset.sum_comm]
  have:∀ j∈range N,(∑ i∈range N,(c i j-c (i+1) j))=c 0 j-c N j:=fun j hj=>by
   have:=X j hj
   have hn:(∑ i∈range N,(c i j-c (i+1) j))=-∑ i∈range N,(c (i+1) j-c i j):=by
    rw[←Finset.sum_neg_distrib];exact sum_congr rfl fun _ _=>by ring
   linarith
  rw[sum_congr rfl this,sum_sub_distrib]
 have B:(∑ i∈range N,∑ j∈range N,(c i j+f i (j+1)-(f i j+c (i+1) j))) =
  (∑ i∈range N,∑ j∈range N,(c i j-c (i+1) j)) +
  (∑ i∈range N,∑ j∈range N,(f i (j+1)-f i j)):=by
  rw[←sum_add_distrib];refine sum_congr rfl fun i _=>?_
  rw[←sum_add_distrib];exact sum_congr rfl fun j _=>by ring
 rw[B,h1,h2] at ad;have sV0:(∑ j∈range N,c 0 j)=qx (fun t=>H (0,t)):=by
  simpa only[c,cast_zero,zero_div] using wf (α:=fun t=>H (0,t))
   (hH.comp (cc0.prodMk ci0).continuousOn fun t ht=>⟨⟨le_rfl,z01⟩,ht⟩) l
 have sVN:(∑ j∈range N,c N j)=qx (fun t=>H (1,t)):=by
  simpa only[c,div_self h.ne'] using wf (α:=fun t=>H (1,t))
   (hH.comp (cc0.prodMk ci0).continuousOn fun t ht=>⟨⟨z01,le_rfl⟩,ht⟩) l
 have sH0:(∑ i∈range N,f i 0)=qx (fun s=>H (s,0)):=by
  simpa only[f,cast_zero,zero_div] using wf (α:=fun s=>H (s,0))
   (hH.comp (ci0.prodMk cc0).continuousOn fun s hs=>⟨hs,⟨le_rfl,z01⟩⟩) l
 have sHN:(∑ i∈range N,f i N)=qx (fun s=>H (s,1)):=by
  simpa only[f,div_self h.ne'] using wf (α:=fun s=>H (s,1))
   (hH.comp (ci0.prodMk cc0).continuousOn fun s hs=>⟨hs,⟨z01,le_rfl⟩⟩) l
 linarith
private lemma kc {H : ℝ × ℝ → vE}
 (b : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1)) (a : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1) = H (s, 0)) :
 qx (fun t=>H (0,t))=qx (fun t=>H (1,t)):=by
 have heq:qx (fun s=>H (s,1))=qx (fun s=>H (s,0)) :=
  vl (b.comp (ci0.prodMk cc0).continuousOn fun s c=>⟨c,⟨z01,le_rfl⟩⟩) a
 linarith[xT b]
private def jN : C(vE, vE) →+ ℤ where
 toFun f:=round (qx (fun t=>f (xV t)))
 map_zero':=by simp[xN]
 map_add' f1 f2:=by
  have c:∀ f:C(vE,vE),ContinuousOn (fun t=>f (xV t)) (Icc 0 1) :=
   fun f=>(f.continuous.comp v9).continuousOn
  obtain⟨b,h⟩:=kh (c f1) (cAg _ (by simpa using wy 1))
  obtain⟨a,g⟩:=kh (c f2) (cAg _ (by simpa using wy 1))
  change round (qx (fun t=>f1 (xV t)+f2 (xV t)))=_
  rw[yb (c f1) (c f2),h,g,show(b:ℝ)+a=((b+a:ℤ):ℝ) by
   push_cast;rfl,round_intCast,round_intCast,round_intCast]
private lemma kx (f : C(vE, vE)) : (jN f : ℝ) = qx (fun t => f (xV t)) := by
 obtain⟨k,c⟩:=kh (f.continuous.comp v9).continuousOn (cAg f (by simpa using wy 1))
 have a:qx (fun t=>f (xV t))=k:=c
 have b:jN f=k:=by change round (qx (fun t=>f (xV t)))=k;rw[a,round_intCast]
 rw[b,a]
private def va {h g : Type} [TpS h] [TpS g]
 (φ : h ≃ₜ g) : jg g ≃+ jg h :=
 let a:∀{A B:Type} [TpS A] [TpS B],C(A,B)→C(B,vE) →+ C(A,vE):=fun m =>
  { toFun:=fun f=>f.comp m,map_zero':=rfl,map_add':=fun _ _=>rfl }
 let b:jg g →+ jg h:=QuotientAddGroup.map _ _
  (a ⟨φ,φ.continuous⟩) fun _ ⟨H,h1⟩=>⟨H.comp ⟨φ,φ.continuous⟩,fun p=>h1 (φ p)⟩
 let c:jg h →+ jg g:=QuotientAddGroup.map _ _
  (a ⟨φ.symm,φ.symm.continuous⟩) fun _ ⟨H,h1⟩=>⟨H.comp ⟨φ.symm,φ.symm.continuous⟩,fun p=>h1 (φ.symm
   p)⟩
 AddEquiv.ofBijective b ⟨fun x y k=>by
  have l:∀ z,c (b z)=z:=fun z=>inductionOn' z fun f =>
   cAg qMk (ContinuousMap.ext fun p=>cAg f (φ.right_inv p))
  rw[←l x,←l y,k],
  fun z=>⟨c z,inductionOn' z fun f =>
   cAg qMk (ContinuousMap.ext fun p=>cAg f (φ.left_inv p))⟩⟩
private lemma kH {α : ℝ → vE} {a b c : ℝ}
 (h1 : ContinuousOn α (uIcc a b)) (h2 : ContinuousOn α (uIcc b c)) :
 zn α a b+zn α b c=zn α a c:=by
 have heq:uIcc a b ∪ uIcc b c=Icc (min (min a b) c) (max (max a b) c):=by
  ext t;simp only[mem_union,uIcc,mem_Icc,min_le_iff,le_max_iff];constructor
  · rintro(⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact⟨h1.elim (fun h=>inl (inl h)) (fun h=>inl (inr h)),
       h2.elim (fun h=>inl (inl h)) (fun h=>inl (inr h))⟩
    · exact⟨h1.elim (fun h=>inl (inr h)) inr,h2.elim (fun h=>inl (inr h)) inr⟩
  · rintro⟨V,S⟩;by_cases htb:t≤b
    · rcases V with (ha | hb) | hc
      · exact inl ⟨inl ha,inr htb⟩
      · exact inl ⟨inr hb,inr htb⟩
      · exact inr ⟨inr hc,inl htb⟩
    · have p:b≤t:=le_of_not_ge htb
      rcases S with (ha | hb) | hc
      · exact inl ⟨inr p,inl ha⟩
      · exact inl ⟨inr p,inr hb⟩
      · exact inr ⟨inl p,inr hc⟩
 have F:ContinuousOn α (Icc (min (min a b) c) (max (max a b) c)):=by
  rw[←heq];intro x G;refine continuousWithinAt_union.mpr ⟨?_,?_⟩
  · by_cases h:x∈uIcc a b;· exact h1 x h
    · have hb : 𝓝[uIcc a b] x=⊥:=empty_mem_iff_bot.mp
       (mem_inf_iff.mpr ⟨(uIcc a b)ᶜ,cIc.isOpen_compl.mem_nhds h,
        uIcc a b,Subset.rfl,(compl_inter_self _).symm⟩)
      rw[ContinuousWithinAt,hb];exact tendsto_bot
  · by_cases h:x∈uIcc b c;· exact h2 x h
    · have hb : 𝓝[uIcc b c] x=⊥:=empty_mem_iff_bot.mp
       (mem_inf_iff.mpr ⟨(uIcc b c)ᶜ,cIc.isOpen_compl.mem_nhds h,
        uIcc b c,Subset.rfl,(compl_inter_self _).symm⟩)
      rw[ContinuousWithinAt,hb];exact tendsto_bot
 set L:=min (min a b) c;set U:=max (max a b) c;have g:a∈Icc L U:=heq▸inl left_mem_uIcc
 have l:b∈Icc L U:=heq▸inl right_mem_uIcc;have f:c∈Icc L U:=heq▸inr right_mem_uIcc
 have m:∀{x y z},x≤y→y≤z→x∈Icc L U→z∈Icc L U →zn α x y+zn α y z=zn α x z:=fun O N G Q =>
  xA O N (F.mono fun t M=>⟨G.1.trans M.1,M.2.trans Q.2⟩)
 have k:∀{x y},x∈Icc L U→y∈Icc L U→zn α y x=-zn α x y:=fun G P =>
  w3 (F.mono fun t M=>⟨(le_min G.1 P.1).trans M.1,M.2.trans (max_le G.2 P.2)⟩)
 rcases le_total a b with s | r<;>rcases le_total b c with q | n <;>
  rcases le_total a c with E | B
 · exact m s q g f
 · exact m s q g f
 · linarith[m E n g l,k f l]
 · linarith[m B s f l,k f g,k f l]
 · linarith[m r E l f,k l g]
 · linarith[m q B l g,k l g,k f g]
 · linarith[m n r f g,k f l,k l g,k f g]
 · linarith[m n r f g,k f l,k l g,k f g]
private lemma qe : (∞ : WithTop ℕ∞) ≠ 0 := by simp
private lemma qS : ContDiff ℝ ∞ smoothTransition :=
 contDiff_infty.mpr fun _=>smoothTransition.contDiff
private lemma qJ (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
 rw[EuclideanSpace.norm_eq,sq_sqrt (sum_nonneg fun _ _=>sqN _),sum_univ_two]
 simp[norm_eq_abs,sq_abs]
private lemma zF (u : E2) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by rw[←qJ,sqrt_sq (nNg u)]
private lemma qC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
 {f g : E → ℝ} (hf : ContDiff ℝ n f) (a : ContDiff ℝ n g) :
 ContDiff ℝ n (fun z=>e2 (f z) (g z)):=by
 rw[contDiff_piLp];intro i;fin_cases i
 · exact hf
 · exact a
private lemma qc (i : Fin 2) {n : WithTop ℕ∞} :
 ContDiff ℝ n (fun u:E2=>u i) :=
 (proj i:E2 →L[ℝ] ℝ).contDiff
private lemma vA (x y : ℝ) :
 HasFDerivAt (fun t:ℝ=>e2 t y) ((cId ℝ ℝ).smulRight (e2 1 0)) x:=by
 have heq:(fun t:ℝ=>e2 t y)=fun t:ℝ=>t•e2 1 0+y•e2 0 1 :=funext fun t=>qf (by simp) (by simp)
 rw[heq];exact((hasFDerivAt_id x).smul_const (e2 1 0)).add_const (y•e2 0 1)
private lemma z7 (x y : ℝ) :
 HasFDerivAt (fun t:ℝ=>e2 x t) ((cId ℝ ℝ).smulRight (e2 0 1)) y:=by
 have heq:(fun t:ℝ=>e2 x t)=fun t:ℝ=>x•e2 1 0+t•e2 0 1 :=funext fun t=>qf (by simp) (by simp)
 rw[heq];exact((hasFDerivAt_id y).smul_const (e2 0 1)).const_add (x•e2 1 0)
private lemma jD : eSg (0 : Fin 2) (1 : ℝ) = e2 1 0 := qf (by simp) (by simp)
private lemma jW : eSg (1 : Fin 2) (1 : ℝ) = e2 0 1 := qf (by simp) (by simp)
private lemma yi (u : E2) :
 u=u 0•eSg 0 (1:ℝ)+u 1•eSg 1 (1:ℝ) :=
 qf (by simp) (by simp)
private lemma kW {S : Type} [TpS S] [ChS E2 S]
 {x : E2} {p : S} (L : TSp I2 x →L[ℝ] TSp I2 p) (v : E2) :
 L v=v 0•L (eSg 0 1)+v 1•L (eSg 1 1) :=
 (cAg L (yi v)).trans ((L.map_add _ _).trans (cA2 (· + ·) (L.map_smul _ _) (L.map_smul _ _)))
private lemma kQ {S : Type} [TpS S] [ChS E2 S]
 (g : qB S) (p : S) (u : TSp I2 p) : 0 ≤ g.inner p u u := by
 by_cases hu:u=0
 · simp[hu]
 · exact(g.pos p u hu).le
private lemma jP {S : Type} [TpS S] [ChS E2 S] (g : qB S) (p : S) {u v : TSp I2 p}
 (c : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
 0<g.inner p u u*g.inner p v v-g.inner p u v^2:=by
 have l:v≠0:=fun h=>one_ne_zero (c 0 1 (by simp[h])).2;have f:0<g.inner p v v:=g.pos p v l
 have k:g.inner p v v•u+(-g.inner p u v)•v≠0:=fun h=>f.ne' (c _ _ h).1;have m:=g.pos p _ k
 simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,g.symm p v u] at m
 have h1:0<g.inner p v v*(g.inner p u u*g.inner p v v-g.inner p u v^2):=by linarith
 exact pos_of_mul_pos_right h1 f.le
private lemma x9 {S : Type} [TpS S] [ChS E2 S]
 (g : qB S) (γ : ℝ → S) : 0 ≤ xD g γ :=
 iNn z01 fun _ _=>srN _
private lemma kl {S : Type} [TpS S] [ChS E2 S]
 (g : qB S) (p q : S) : 0 ≤ ql g p q :=
 sInf_nonneg fun _ ⟨γ,_,_,_,a⟩=>a▸x9 g γ
private lemma zv {S : Type} [TpS S] [ChS E2 S] (g : qB S) {γ : ℝ → S} (a : ContMDiff I1 I2 ∞ γ) :
 ql g (γ 0) (γ 1)≤xD g γ :=
 csInf_le ⟨0,fun _ ⟨b,_,_,_,c⟩=>c▸x9 g b⟩ ⟨γ,a,rfl,rfl,rfl⟩
private lemma qz {S : Type} [TpS S] [ChS E2 S]
 [IsManifold I2 ∞ S] (g : qB S) {γ : ℝ → S} (B : ContMDiff I1 I2 ∞ γ) :
 Continuous (fun t:ℝ=>√(g.inner (γ t) (mfderiv I1 I2 γ t (1:ℝ))
   (mfderiv I1 I2 γ t (1:ℝ)))):=by
 refine Continuous.sqrt (continuous_iff_continuousAt.mpr fun f=>?_)
 let e:=chartAt E2 (γ f);have he:e∈atlas E2 S:=cMA E2 (γ f)
 have l:γ f∈e.source:=mCS E2 (γ f);let c:ℝ→E2:=e∘γ
 have b:ContDiffAt ℝ ∞ c f :=contMDiffAt_iff_contDiffAt.mp ((cMx (cMM (I:=I2) (γ f))
    l).comp f B.contMDiffAt)
 have h:∀ᶠ t in 𝓝 f,γ t∈e.source :=
  B.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds l)
 have q:∀ᶠ t in 𝓝 f,g.inner (γ t) (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ)) =
  ∑ i:Fin 2,∑ j:Fin 2,(deriv c t i*deriv c t j) *g.inner (e.symm (c t))
    (mfderiv I2 I2 e.symm (c t) (eSg i 1))
    (mfderiv I2 I2 e.symm (c t) (eSg j 1)):=by
  have r:ContDiffAt ℝ 1 c f:=b.of_le (by simp)
  filter_upwards[h,r.eventually (by simp)] with t V M
  have a:c t∈e.target:=e.map_source V;have n:γ =ᶠ[𝓝 t] e.symm∘c:=by
   filter_upwards[B.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds V)] with s X
   exact(e.left_inv X).symm
  have p:MDifferentiableAt I2 I2 e.symm (c t) :=((cMO (cMM (I:=I2) (γ f))).mdifferentiableOn
    one_ne_zero (c t) a).mdifferentiableAt (e.open_target.mem_nhds a)
  have z:MDifferentiableAt I1 I2 c t :=
   (contMDiffAt_iff_contDiffAt.mpr M).mdifferentiableAt one_ne_zero
  have Q:mfderiv I1 I2 γ t (1:ℝ) =
   mfderiv I2 I2 e.symm (c t) (deriv c t):=by
   have h1:=cAg (fun L=>L (1:ℝ)) (n.mfderiv_eq.trans (mfderiv_comp t p z));refine h1.trans ?_
   change mfderiv I2 I2 e.symm (c t) (mfderiv I1 I2 c t (1:ℝ))=_;congr 1
   rw[mfderiv_eq_fderiv];exact(M.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm
  have P:e.symm (c t)=γ t:=e.left_inv V;have y:=kW (mfderiv I2 I2 e.symm (c t)) (deriv c t)
  rw[Q,show g.inner (γ t) (mfderiv I2 I2 e.symm (c t) (deriv c t))
   (mfderiv I2 I2 e.symm (c t) (deriv c t)) =
   g.inner (e.symm (c t)) (mfderiv I2 I2 e.symm (c t) (deriv c t))
    (mfderiv I2 I2 e.symm (c t) (deriv c t)) from by
   generalize mfderiv I2 I2 e.symm (c t) (deriv c t)=w
   revert w;rw[P];intro;rfl]
  refine(cA2 (fun u v=>g.inner (e.symm (c t)) u v) y y).trans ?_
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,sum_univ_two];ring
 refine ContinuousAt.congr ?_ (EventuallyEq.symm q)
 have G:ContinuousAt (deriv c) f:=by
  obtain⟨u,hu,U⟩:=(b.of_le (by simp:(1:WithTop ℕ∞)≤∞)).contDiffOn (m:=1) le_rfl (by simp)
  obtain⟨v,N,E,O⟩:=mem_nhds_iff.mp (by simpa using hu)
  exact((U.mono N).continuousOn_deriv_of_isOpen E le_rfl).continuousAt (E.mem_nhds O)
 have F:∀ k:Fin 2,Continuous (fun v:E2=>v k) :=fun k=>(proj k:E2 →L[ℝ] ℝ).continuous
 change Tendsto _ (𝓝 f) (𝓝 _);refine tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j _=>?_
 have h1:ContinuousAt (fun t=>deriv c t i*deriv c t j) f :=
  ((F i).continuousAt.comp G).mul ((F j).continuousAt.comp G)
 have h2:ContinuousAt (fun t=>g.inner (e.symm (c t)) (mfderiv I2 I2 e.symm (c t) (eSg i 1))
  (mfderiv I2 I2 e.symm (c t) (eSg j 1))) f :=
  cAt (g:=fun x:E2=>g.inner (e.symm x) (mfderiv I2 I2 e.symm x (eSg i 1))
    (mfderiv I2 I2 e.symm x (eSg j 1)))
   ((g.smooth e he i j).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source l)))
   b.continuousAt
 exact(h1.mul h2).tendsto
private def zB {S : Type} (b a : ℝ → S) (t : ℝ) : S :=
 if t≤1/2 then b (smoothTransition (3*t))
 else a (smoothTransition (3*t-2))
private lemma jY {S : Type} (a b : ℝ → S) : zB a b 0 = a 0 := by simp[zB]
private lemma wd {S : Type} (b a : ℝ → S) : zB b a 1 = a 1 := by
 rw[zB,if_neg (by norm_num)];norm_num
private lemma vC {S : Type} [TpS S] [ChS E2 S]
 {c b : ℝ → S} (h₁ : ContMDiff I1 I2 ∞ c) (h₂ : ContMDiff I1 I2 ∞ b)
 (a : c 1 = b 0) : ContMDiff I1 I2 ∞ (zB c b) := fun l => by
 have g:ContMDiff I1 I1 ∞ (fun t:ℝ=>smoothTransition (3*t)) :=
  contMDiff_iff_contDiff.mpr (qS.comp (cd0.mul cdi))
 have f:ContMDiff I1 I1 ∞ (fun t:ℝ=>smoothTransition (3*t-2)) :=contMDiff_iff_contDiff.mpr
   (qS.comp ((cd0.mul cdi).sub cd0))
 by_cases ht:l<2/3
 · refine(h₁.comp g).contMDiffAt.congr_of_eventuallyEq ?_
   filter_upwards[gt_mem_nhds ht] with t h
   dsimp[zB];split_ifs with k
   · rfl
   · rw[smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.one_of_one_le (by linarith),a]
 · refine(h₂.comp f).contMDiffAt.congr_of_eventuallyEq ?_
   filter_upwards[lt_mem_nhds (show(1:ℝ)/3<l by linarith)] with t h
   dsimp[zB];split_ifs with k
   · rw[smoothTransition.one_of_one_le (by linarith),
      smoothTransition.zero_of_nonpos (by linarith),a]
   · rfl
private lemma wh {S : Type} [TpS S] [ChS E2 S]
 [IsManifold I2 ∞ S] (g : qB S) {γ : ℝ → S} (p : ContMDiff I1 I2 ∞ γ)
 {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (k : Monotone φ) (a b : ℝ) :
 (∫ t in a..b,√(g.inner (γ (φ t)) (mfderiv I1 I2 (γ∘φ) t (1:ℝ))
  (mfderiv I1 I2 (γ∘φ) t (1:ℝ)))) =
 ∫ u in φ a..φ b,√(g.inner (γ u) (mfderiv I1 I2 γ u (1:ℝ)) (mfderiv I1 I2 γ u (1:ℝ))):=by
 let f:ℝ→ℝ:=fun u=>√(g.inner (γ u) (mfderiv I1 I2 γ u (1:ℝ)) (mfderiv I1 I2 γ u (1:ℝ)))
 have c:Continuous f:=qz g p
 have heq:∀ t:ℝ,√(g.inner (γ (φ t)) (mfderiv I1 I2 (γ∘φ) t (1:ℝ))
  (mfderiv I1 I2 (γ∘φ) t (1:ℝ)))=deriv φ t*f (φ t):=fun t=>by
  have m:DifferentiableAt ℝ φ t:=h.differentiable qe t
  have r:mfderiv I1 I2 (γ∘φ) t (1:ℝ) =deriv φ t•mfderiv I1 I2 γ (φ t) (1:ℝ):=by
   have z:=cAg (fun L=>L (1:ℝ)) (mfderiv_comp t (p.mdifferentiable qe (φ t))
     ((contMDiff_iff_contDiff.mpr h).mdifferentiable qe t))
   refine z.trans ?_
   change mfderiv I1 I2 γ (φ t) (mfderiv I1 I1 φ t (1:ℝ))=_
   have h1:mfderiv I1 I1 φ t (1:ℝ)=deriv φ t•(1:ℝ):=by
    rw[mfderiv_eq_fderiv,smul_eq_mul,mul_one];exact m.hasFDerivAt.hasDerivAt.deriv.symm
   exact(cAg (mfderiv I1 I2 γ (φ t)) h1).trans ((mfderiv I1 I2 γ (φ t)).map_smul (deriv φ t) (1:ℝ))
  have q:0≤deriv φ t:=k.deriv_nonneg;rw[r];simp only[map_smul,lSA,smul_eq_mul]
  rw[show deriv φ t*(deriv φ t*g.inner (γ (φ t)) _ _) =deriv φ t^2*g.inner (γ (φ t)) _ _ by ring,
   sqrt_mul (sqN _),sqrt_sq q]
 simp_rw[heq];have n:ContDiff ℝ 1 φ:=h.of_le (by simp)
 let G:ℝ→ℝ:=fun u=>∫ s in (0:ℝ)..u,f s
 have x:∀ u:ℝ,HasDerivAt G (f u) u:=fun u =>iHD (c.intervalIntegrable 0 u)
   (c.stronglyMeasurableAtFilter volume (𝓝 u)) c.continuousAt
 have l:∀ t:ℝ,HasDerivAt (G∘φ) (deriv φ t*f (φ t)) t:=fun t=>by
  simpa[mul_comm] using(x (φ t)).scomp t (h.differentiable qe t).hasDerivAt
 rw[iFt (fun t _=>l t)
  (((n.continuous_deriv le_rfl).mul (c.comp h.continuous)).intervalIntegrable a b),
  comp_apply,comp_apply]
 have y:(∫ s in (0:ℝ)..φ a,f s)+(∫ s in φ a..φ b,f s) =∫ s in (0:ℝ)..φ b,f s :=iAj
   (c.intervalIntegrable 0 (φ a)) (c.intervalIntegrable (φ a) (φ b))
 dsimp only[G];linarith
private lemma wN {S : Type} [TpS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) {b a : ℝ → S}
 (h₁ : ContMDiff I1 I2 ∞ b) (h₂ : ContMDiff I1 I2 ∞ a)
 (l : b 1 = a 0) :
 xD g (zB b a)=xD g b+xD g a:=by
 have p:=qz g (vC h₁ h₂ l);unfold xD curveLength
 rw[←iAj (p.intervalIntegrable 0 (1/2)) (p.intervalIntegrable (1/2) 1)]
 let f:ℝ→ℝ:=fun t=>smoothTransition (3*t);let c:ℝ→ℝ:=fun t=>smoothTransition (3*t-2)
 have E:ContDiff ℝ ∞ f:=qS.comp (cd0.mul cdi)
 have B:ContDiff ℝ ∞ c :=qS.comp ((cd0.mul cdi).sub cd0)
 have r:Monotone f:=fun _ _ h=>smoothTransition.monotone (by linarith)
 have q:Monotone c:=fun _ _ h=>smoothTransition.monotone (by linarith)
 have y:(∫ t in (0:ℝ)..(1/2),√(g.inner (zB b a t) (mfderiv I1 I2 (zB b a) t (1:ℝ))
  (mfderiv I1 I2 (zB b a) t (1:ℝ)))) =
  ∫ t in (0:ℝ)..(1/2),√(g.inner (b (f t))
  (mfderiv I1 I2 (b∘f) t (1:ℝ))
  (mfderiv I1 I2 (b∘f) t (1:ℝ))) :=
  iCg fun t F=>by
   rw[uIcc_of_le (by norm_num)] at F;have z:zB b a =ᶠ[𝓝 t] b∘f:=by
    filter_upwards[gt_mem_nhds (show t<2/3 by linarith[F.2])] with s N
    dsimp[zB,f];split_ifs with G
    · rfl
    · rw[smoothTransition.zero_of_nonpos (by linarith),
       smoothTransition.one_of_one_le (by linarith),l]
   have k:∀(n m:ℝ→S),n =ᶠ[𝓝 t] m →g.inner (n t) (mfderiv I1 I2 n t (1:ℝ))
     (mfderiv I1 I2 n t (1:ℝ)) =
    g.inner (m t) (mfderiv I1 I2 m t (1:ℝ)) (mfderiv I1 I2 m t (1:ℝ)):=fun n m he=>by
    refine (congrArg (fun L=>g.inner (n t) (L (1:ℝ)) (L (1:ℝ))) (he.mfderiv_eq (I:=I1))).trans ?_
    exact (fun {a b}(h:b=a) w=>(by cases h;rfl:_=g.inner b w w)) he.self_of_nhds.symm _
   exact cAg sqrt (k _ _ z)
 have x:(∫ t in (1/2:ℝ)..1,√(g.inner (zB b a t) (mfderiv I1 I2 (zB b a) t (1:ℝ))
  (mfderiv I1 I2 (zB b a) t (1:ℝ)))) =
  ∫ t in (1/2:ℝ)..1,√(g.inner (a (c t))
  (mfderiv I1 I2 (a∘c) t (1:ℝ))
  (mfderiv I1 I2 (a∘c) t (1:ℝ))) :=
  iCg fun t F=>by
   rw[uIcc_of_le (by norm_num)] at F;have z:zB b a =ᶠ[𝓝 t] a∘c:=by
    filter_upwards[lt_mem_nhds (show(1:ℝ)/3<t by linarith[F.1])] with s N
    dsimp[zB,c];split_ifs with G
    · rw[smoothTransition.one_of_one_le (by linarith),
       smoothTransition.zero_of_nonpos (by linarith),l]
    · rfl
   have k:∀(n m:ℝ→S),n =ᶠ[𝓝 t] m →g.inner (n t) (mfderiv I1 I2 n t (1:ℝ))
     (mfderiv I1 I2 n t (1:ℝ)) =
    g.inner (m t) (mfderiv I1 I2 m t (1:ℝ)) (mfderiv I1 I2 m t (1:ℝ)):=fun n m he=>by
    refine (congrArg (fun L=>g.inner (n t) (L (1:ℝ)) (L (1:ℝ))) (he.mfderiv_eq (I:=I1))).trans ?_
    exact (fun {a b}(h:b=a) w=>(by cases h;rfl:_=g.inner b w w)) he.self_of_nhds.symm _
   exact cAg sqrt (k _ _ z)
 rw[y,x,wh g h₁ E r,wh g h₂ B q,
  show f 0=0 by simp[f],
  show f (1/2)=1 from smoothTransition.one_of_one_le (by norm_num),
  show c (1/2)=0 from smoothTransition.zero_of_nonpos (by norm_num),
  show c 1=1 by dsimp[c];norm_num]
private lemma za {S : Type} [TpS S] [CnS S] [ChS E2 S] [IsManifold I2 ∞ S] (p q : S) :
 ∃ γ:ℝ→S,ContMDiff I1 I2 ∞ γ∧γ 0=p∧γ 1=q:=by
 let R:S→S→Prop:=fun a b =>∃ γ:ℝ→S,ContMDiff I1 I2 ∞ γ∧γ 0=a∧γ 1=b
 have l:∀ a,R a a:=fun a=>⟨fun _=>a,contMDiff_const,rfl,rfl⟩
 have s:∀{a b},R a b→R b a:=fun⟨γ,F,h0,h1⟩ =>⟨fun t=>γ (1-t),
   F.comp (contMDiff_iff_contDiff.mpr (cd0.sub cdi)),
   by simpa using h1,by simpa using h0⟩
 have g:∀{a b c},R a b→R b c→R a c :=fun⟨E,h₁,aa,Y⟩ ⟨B,h₂,X,V⟩ =>⟨zB E B,vC h₁ h₂ (Y.trans X.symm),
    (jY E B).trans aa,(wd E B).trans V⟩
 have m:∀ a,IsOpen {b:S | R a b}:=fun a =>
  isOpen_iff_mem_nhds.mpr fun b hb=>by
   let e:=chartAt E2 b;have n:b∈e.source:=mCS E2 b
   obtain⟨r,hr,y⟩:=oMp.mp e.open_target (e b) (e.map_source n);have x:e.symm '' ball (e b) r∈𝓝 b:=by
    filter_upwards[(e.continuousAt n).preimage_mem_nhds (bNh (e b) hr),
     e.open_source.mem_nhds n] with z hz G
    exact⟨e z,hz,e.left_inv G⟩
   filter_upwards[x] with z ⟨w,hw,M⟩
   refine g hb ?_
   let f:ℝ→E2:=fun t =>(1-smoothTransition t)•e b+smoothTransition t•w
   have k:ContDiff ℝ ∞ f :=((cd0.sub qS).smul cd0).add (qS.smul cd0)
   have h:∀ t:ℝ,f t∈e.target:=fun t=>y (by
    have N:=smoothTransition.nonneg t;have hs1:=smoothTransition.le_one t
    rw[mem_ball,dEq,
     show f t-e b=smoothTransition t•(w-e b) by dsimp[f];module,
     norm_smul,norm_of_nonneg N]
    have hwr:‖w-e b‖ < r:=by simpa[dEq] using hw
    nlinarith[nNg (w-e b)])
   exact⟨e.symm∘f,fun t =>((cMO (cMM (I:=I2) b)).contMDiffAt
     (e.open_target.mem_nhds (h t))).comp t
     (contMDiff_iff_contDiff.mpr k).contMDiffAt,
    by simp[f,e.left_inv n],by simp[f,M]⟩
 have Q:IsClosed {b:S | R p b}:=by
  rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro b P
  filter_upwards[(m b).mem_nhds (l b)] with z U O
  exact P (g O (s U))
 exact Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨Q,m p⟩ ⟨p,l p⟩) q
private lemma j3 {S : Type} [TpS S] [ChS E2 S]
 (g : qB S) (p : S) : ql g p p = 0 := by
 refine le_antisymm ?_ (kl g p p)
 have h:=zv g (γ:=fun _=>p) contMDiff_const;have b:xD g (fun _=>p)=0:=by
  unfold xD curveLength
  have a:∀ t:ℝ,mfderiv I1 I2 (fun _:ℝ=>p) t (1:ℝ)=0:=fun t=>by rw[mfderiv_const];rfl
  simp_rw[a];simp only[map_zero,sqrt_zero,integral_zero]
 rwa[b] at h
private lemma w6 {S : Type} [TpS S] [CnS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) (p q : S) :
 ql g p q=ql g q p:=by
 suffices ∀ a b:S,ql g a b≤ql g b a from le_antisymm (this p q) (this q p)
 intro a b;refine le_csInf (let ⟨γ,f,y,h1⟩:=za b a;⟨_,γ,f,y,h1,rfl⟩) ?_
 rintro _ ⟨γ,f,y,h1,rfl⟩;let c:ℝ→S:=fun t=>γ (1-t)
 have l:ContMDiff I1 I2 ∞ c :=f.comp (contMDiff_iff_contDiff.mpr (cd0.sub cdi))
 have x:c 0=a:=by simpa[c] using h1
 have r:c 1=b:=by simpa[c] using y
 refine(x▸r▸zv g l).trans (le_of_eq ?_)
 unfold xD curveLength
 have m:∀ t:ℝ,√(g.inner (c t) (mfderiv I1 I2 c t (1:ℝ)) (mfderiv I1 I2 c t (1:ℝ))) =
  √(g.inner (γ (1-t)) (mfderiv I1 I2 γ (1-t) (1:ℝ))
   (mfderiv I1 I2 γ (1-t) (1:ℝ))):=fun t=>by
  have n:mfderiv I1 I2 c t (1:ℝ)=-mfderiv I1 I2 γ (1-t) (1:ℝ):=by
   let h:ℝ→ℝ:=fun s=>1-s;have k:ContDiff ℝ ∞ h:=cd0.sub cdi
   have z:=cAg (fun L=>L (1:ℝ)) (mfderiv_comp t (f.mdifferentiable qe (h t))
     ((contMDiff_iff_contDiff.mpr k).mdifferentiable qe t))
   refine z.trans ?_
   change mfderiv I1 I2 γ (h t) (mfderiv I1 I1 h t (1:ℝ))=_
   have hd:HasDerivAt h (-1) t:=by simpa[h] using(dId t).const_sub (1:ℝ)
   have hf:mfderiv I1 I1 h t (1:ℝ)=-(1:ℝ):=by
    rw[mfderiv_eq_fderiv];exact(cAg (fun L=>L (1:ℝ)) hd.hasFDerivAt.fderiv).trans
     (by change (1:ℝ)•(-(1:ℝ))=-(1:ℝ);exact one_smul _ _)
   exact(cAg (mfderiv I1 I2 γ (h t)) hf).trans ((mfderiv I1 I2 γ (h t)).map_neg (1:ℝ))
  simp[c,n]
 simp_rw[m]
 simpa using integral_comp_sub_left (fun u=>√(g.inner (γ u) (mfderiv I1 I2 γ u (1:ℝ))
   (mfderiv I1 I2 γ u (1:ℝ)))) (1:ℝ) (a:=0) (b:=1)
private lemma zj {S : Type} [TpS S] [CnS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) (p q r : S) :
 ql g p r≤ql g p q+ql g q r:=by
 refine le_of_forall_pos_le_add fun ε hε=>?_
 have b : {L:ℝ | ∃ γ:ℝ→S,ContMDiff I1 I2 ∞ γ ∧γ 0=p∧γ 1=q∧L=xD g γ}.Nonempty :=
  let ⟨γ,hγ,h0,h1⟩:=za p q;⟨xD g γ,γ,hγ,h0,h1,rfl⟩
 have a : {L:ℝ | ∃ γ:ℝ→S,ContMDiff I1 I2 ∞ γ ∧γ 0=q∧γ 1=r∧L=xD g γ}.Nonempty :=
  let ⟨γ,hγ,h0,h1⟩:=za q r;⟨xD g γ,γ,hγ,h0,h1,rfl⟩
 obtain⟨_,⟨n,h₁,l,h,rfl⟩,hl1⟩:=eLC b (lt_add_of_pos_right (ql g p q) (half_pos hε))
 obtain⟨_,⟨m,h₂,f,k,rfl⟩,hl2⟩:=eLC a (lt_add_of_pos_right (ql g q r) (half_pos hε))
 have c:=zv g (vC h₁ h₂ (h.trans f.symm));rw[jY,l,wd,k,wN g h₁ h₂ (h.trans f.symm)] at c;linarith
private lemma vY {S : Type} [TpS S] [CnS S]
 [ChS E2 S] [IsManifold I2 ∞ S] {b a : qB S} {c : ℝ} (y : 0 ≤ c)
 (m : ∀ p u, b.inner p u u ≤ c ^ 2 * a.inner p u u) (p q : S) :
 ql b p q≤c*ql a p q:=by
 have r : {L:ℝ | ∃ γ:ℝ→S,ContMDiff I1 I2 ∞ γ ∧γ 0=p∧γ 1=q∧L=xD a γ}.Nonempty :=
  let ⟨γ,f,n,h1⟩:=za p q;⟨xD a γ,γ,f,n,h1,rfl⟩
 refine le_of_forall_pos_le_add fun x hε=>?_
 by_cases hc0:c=0
 · subst hc0;obtain⟨γ,f,n,h1⟩:=za p q;have hL:xD b γ=0 :=
    (iCg fun t _=>by
     have k:=m (γ t) (mfderiv I1 I2 γ t (1:ℝ));have l:=kQ b (γ t) (mfderiv I1 I2 γ t (1:ℝ))
     simp[le_antisymm (by simpa using k) l]).trans integral_zero
   have hd:=n▸h1▸zv b f;linarith
 · have g:0<c:=lLN y (nSy hc0)
   obtain⟨_,⟨γ,f,n,h1,rfl⟩,hl⟩:=eLC r (lt_add_of_pos_right (ql a p q) (div_pos hε g))
   have z:xD b γ≤c*xD a γ:=by
    unfold xD curveLength;rw[←iCl];refine iMo z01 ((qz b f).intervalIntegrable 0 1)
     (((qz a f).intervalIntegrable 0 1).const_mul c) fun t _=>?_
    refine(srL (m _ _)).trans ?_
    rw[sqrt_mul (sqN c),sqrt_sq y]
   have hd:=n▸h1▸zv b f;have s:c*xD a γ<c*ql a p q+x:=by
    have h:=mul_lt_mul_of_pos_left hl g;rwa[mul_add,mul_div_cancel₀ x g.ne'] at h
   linarith
private lemma wK {S : Type} [TpS S] [CpS S] [CnS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) :
 ∃ D:ℝ,0≤D∧∀ p q:S,ql g p q≤D:=by
 obtain⟨b⟩:Nonempty S:=inferInstance;have G:∀ q:S,∃ U∈𝓝 q,∃ M:ℝ,0≤M∧∀ z∈U,ql g q z≤M:=fun q=>by
  let e:=chartAt E2 q;have he:=cMA E2 q;have l:=mCS E2 q
  obtain⟨r,hr,hb⟩:=oMp.mp e.open_target (e q) (e.map_source l)
  have n:cBl (e q) (r/2)⊆e.target :=(cBB (half_lt_self hr)).trans hb
  let F:E2→ℝ:=fun x=>∑ i:Fin 2,∑ j:Fin 2,|g.inner (e.symm x) (mfderiv I2 I2 e.symm x (eSg i 1))
    (mfderiv I2 I2 e.symm x (eSg j 1))|
  obtain⟨xm,_,E⟩:=(iCB (e q) (r/2)).exists_isMaxOn ⟨e q,mCB (half_pos hr).le⟩
   (cFS _ fun i _=>cFS _ fun j _ =>((g.smooth e he i j).continuousOn.mono n).abs)
  let B:ℝ:=max 1 (F xm);let φ:=smoothTransition;have c:ContDiff ℝ 1 φ:=smoothTransition.contDiff
  refine⟨e.symm '' ball (e q) (r/2),?_,(r/2)*√B,by positivity,?_⟩
  · filter_upwards[(e.continuousAt l).preimage_mem_nhds (bNh _ (half_pos hr)),
     e.open_source.mem_nhds l] with z hz hs using⟨e z,hz,e.left_inv hs⟩
  · rintro _ ⟨w,hw,rfl⟩;have m:‖w-e q‖≤r/2:=(by simpa[dEq] using hw:‖w-e q‖ < r/2).le
    let a:ℝ→E2:=fun t=>e q+t•(w-e q);have P:ContDiff ℝ ∞ (a∘φ) :=(cd0.add (cdi.smul cd0)).comp qS
    have h:∀ t,a (φ t)∈cBl (e q) (r/2):=fun t=>by
     rw[mem_closedBall,dEq]
     simp only[a,φ,add_sub_cancel_left,norm_smul,norm_of_nonneg (smoothTransition.nonneg t)]
     exact(mul_le_of_le_one_left (nNg _) (smoothTransition.le_one t)).trans m
    have O:ContMDiff I1 I2 ∞ (e.symm∘a∘φ):=fun t =>((cSM (sMA he)
      (n (h t))).comp t P.contMDiff.contMDiffAt)
    refine((show(e.symm∘a∘φ) 0=q by simp[φ,a,e.left_inv l]) ▸
     (show(e.symm∘a∘φ) 1=e.symm w by simp[φ,a])▸zv g O).trans
     ((iMo z01 ((qz g O).intervalIntegrable 0 1)
      (((c.continuous_deriv le_rfl).intervalIntegrable 0 1).mul_const ((r/2)*√B))
       fun t _=>?_).trans
      (by
       have hi:(∫ s in 0..1,deriv φ s)=1:=by
        simpa[φ] using iFt (fun s _=>(c.differentiable one_ne_zero s).hasDerivAt)
         ((c.continuous_deriv le_rfl).intervalIntegrable 0 1)
       rw[integral_mul_const,hi,one_mul]))
    have hd:HasDerivAt (a∘φ) (deriv φ t•(w-e q)) t:=by
     simpa[one_smul] using(((dId (φ t)).smul_const (w-e q)).const_add (e q)).scomp
      t (c.differentiable one_ne_zero t).hasDerivAt
    have ad:mfderiv I1 I2 (e.symm∘a∘φ) t (1:ℝ) =
     deriv φ t•mfderiv I2 I2 e.symm (a (φ t)) (w-e q):=by
     have hc:=dFL (mfderiv_comp t ((cSM (sMA he) (n (h t))).mdifferentiableAt qe)
      (P.contMDiff.mdifferentiable qe t)) (1:ℝ)
     have hf:mfderiv I1 I2 (a∘φ) t (1:ℝ)=deriv φ t•(w-e q):=by
      rw[mfderiv_eq_fderiv];exact(dFL hd.hasFDerivAt.fderiv (1:ℝ)).trans (one_smul ℝ _)
     exact hc.trans ((cAg (mfderiv I2 I2 e.symm (a (φ t))) hf).trans ((mfderiv I2 I2 e.symm (a (φ
      t))).map_smul _ _))
    have X:0≤deriv φ t:=smoothTransition.monotone.deriv_nonneg
    rw[ad,map_smul₂,map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,sqrt_mul (sqN _),sqrt_sq X]
    refine mlL (by
     rw[←sqrt_sq (half_pos hr).le,←sqrt_mul (sqN _)];refine srL ?_
     have k:∀ i j:Fin 2,(w-e q) i*(w-e q) j *
      g.inner (e.symm (a (φ t))) (mfderiv I2 I2 e.symm (a (φ t)) (eSg i 1))
       (mfderiv I2 I2 e.symm (a (φ t)) (eSg j 1)) ≤
      (r/2)^2*|g.inner (e.symm (a (φ t))) (mfderiv I2 I2 e.symm (a (φ t)) (eSg i 1))
       (mfderiv I2 I2 e.symm (a (φ t)) (eSg j 1))|:=fun i j =>
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mlR (by
       rw[abs_mul,sq];exact mul_le_mul (by simpa using(PiLp.norm_apply_le (w-e q) i).trans m)
        (by simpa using(PiLp.norm_apply_le (w-e q) j).trans m)
        (aNn _) (half_pos hr).le) (aNn _)))
     have y:F (a (φ t))≤B:=(E (h t)).trans (le_max_right _ _)
     dsimp only[F] at y;simp only[sum_univ_two] at y
     have N:=kW (mfderiv I2 I2 e.symm (a (φ t))) (w-e q);change g.inner (e.symm (a (φ t))) _ _≤_
     rw[N];simp only[map_add,map_smul,lAA,lSA,smul_eq_mul]
     linarith[k 0 0,k 0 1,k 1 0,k 1 1,mlL y (sqN (r/2))]) X
 choose U hU M Y ag using G
 choose V af ae ab using fun q=>mem_nhds_iff.mp (hU q)
 obtain⟨F,hF⟩:=isCompact_univ.elim_finite_subcover V ae fun q _=>Set.mem_iUnion.mpr ⟨q,ab q⟩
 let C:ℝ:=∑ q∈F,(ql g b q+M q);have Q:∀ z,ql g b z≤C:=fun z=>by
  obtain⟨q,ac,aa⟩:=mem_iUnion₂.mp (hF (mem_univ z))
  exact((zj g b q z).trans (add_le_add_right (ag q z (af q aa)) _)).trans
   (Finset.single_le_sum (f:=fun x=>ql g b x+M x) (fun x _=>add_nonneg (kl g b x) (Y x)) ac)
 exact⟨2*C,mlN zero_le_two (sum_nonneg fun q _ =>
  add_nonneg (kl g b q) (Y q)),fun p q =>
  (zj g p b q).trans (by rw[w6 g p b];linarith[Q p,Q q])⟩
private lemma jL {a b c m M : ℝ} (U : 0 < m) (hM : m ≤ M)
 (P : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → a * x ^ 2 + 2 * c * x * y + b * y ^ 2 ≤ M ^ 2)
 (E : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → m ^ 2 ≤ a * x ^ 2 + 2 * c * x * y + b * y ^ 2) :
 a≤(M/m)*√(a*b-c^2):=by
 have ab:0<a:=lLe (sq_pos_of_pos U) (by simpa using E 1 0 (by norm_num))
 let s:ℝ:=√((a-b)^2+4*c^2);have N:0≤s:=srN _;have l:s^2=(a-b)^2+4*c^2:=sq_sqrt (by positivity)
 let f:ℝ:=(a+b+s)/2;let g:ℝ:=(a+b-s)/2;have F:f*g=a*b-c^2:=by dsimp[f,g];linear_combination -l/4
 have p : |a-b|≤s :=abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith[l,sqN c]) N);have Q:f≤M^2:=by
  by_cases hs:s=0
  · have aa:a=b:=by nlinarith[l,sqN c]
    have ha:a≤M^2:=by simpa using P 1 0 (by norm_num)
    dsimp[f];linarith
  · have V:0<s:=lLN N (nSy hs);let k:ℝ:=a-b+s;let h:ℝ:=2*c
    by_cases hvx:k=0
    · have hb:b≤M^2:=by simpa using P 0 1 (by norm_num)
      dsimp[f];dsimp[k] at hvx;linarith
    · have ad:0<k:=lLN (by dsimp[k];linarith[(abs_le.mp p).1]) (nSy hvx)
      have G:k^2+h^2=2*s*k:=by dsimp[k,h];linear_combination -l
      let r:ℝ:=√(k^2+h^2);have B:0 < r:=sqrt_pos.mpr (by rw[G];positivity)
      have O:r^2=k^2+h^2:=sq_sqrt (by positivity)
      have hq:=P (k/r) (h/r) (by field_simp[B.ne'];linarith)
      have Y:a*k^2+2*c*k*h+b*h^2=f*(k^2+h^2):=by dsimp[k,h,f];linear_combination -((a-b+s)/2)*l
      have X:a*(k/r)^2+2*c*(k/r)*(h/r)+b*(h/r)^2=f:=by field_simp[B.ne'];rw[O];linarith
      linarith
 have q:m^2≤g:=by
  by_cases hs:s=0
  · have aa:a=b:=by nlinarith[l,sqN c]
    have ha:m^2≤a:=by simpa using E 1 0 (by norm_num)
    dsimp[g];linarith
  · have V:0<s:=lLN N (nSy hs);let k:ℝ:=-2*c;let h:ℝ:=a-b+s
    by_cases hvy:h=0
    · have ha:m^2≤a:=by simpa using E 1 0 (by norm_num)
      dsimp[g];dsimp[h] at hvy;linarith
    · have ac:0<h:=lLN (by dsimp[h];linarith[(abs_le.mp p).1]) (nSy hvy)
      have G:k^2+h^2=2*s*h:=by dsimp[k,h];linear_combination -l
      let r:ℝ:=√(k^2+h^2);have B:0 < r:=sqrt_pos.mpr (by rw[G];positivity)
      have O:r^2=k^2+h^2:=sq_sqrt (by positivity)
      have hq:=E (k/r) (h/r) (by field_simp[B.ne'];linarith)
      have Y:a*k^2+2*c*k*h+b*h^2=g*(k^2+h^2):=by dsimp[k,h,g];linear_combination ((a-b+s)/2)*l
      have X:a*(k/r)^2+2*c*(k/r)*(h/r)+b*(h/r)^2=g:=by field_simp[B.ne'];rw[O];linarith
      linarith
 have z:a≤f:=by dsimp[f];linarith[(abs_le.mp p).2]
 have n:0 < f:=lLe ab z;have S:0≤M/m:=dvN (U.le.trans hM) U.le
 rw[show(M/m)*√(a*b-c^2) =√((M/m)^2*(a*b-c^2)) by rw[sqrt_mul (sqN _),sqrt_sq S]]
 refine le_sqrt_of_sq_le ?_
 rw[←F];have h1:a^2≤f^2:=sq_le_sq' (by linarith) z;have h2:M^2*f≤(M/m)^2*(f*g):=by
  have h2a:=mlL (mlL q n.le) (sqN (M/m));have h2b:(M/m)^2*(f*m^2)=M^2*f:=by field_simp[U.ne']
  linarith
 nlinarith
private lemma zk {S : Type} [TpS S] [ChS E2 S]
 (ori : vb S) : zO ori (dRf I2 S ∞) := fun p u v h => by
 have a:∀ w:TSp I2 p,mfderiv I2 I2 (dRf I2 S ∞) p w=w:=fun w=>by
  change mfderiv I2 I2 (id:S→S) p w=w;rw[mfderiv_id];rfl
 rw[a u,a v];exact h
private lemma xI {S : Type} [TpS S] [ChS E2 S] :
 x0 (dRf I2 S ∞) :=
 ⟨fun _=>dRf I2 S ∞,contMDiff_snd,rfl,rfl⟩
private lemma zH {S : Type} [TpS S] [ChS E2 S] {g₁ g₂ : qB S} {m M : ℝ} (q : 0 < m) (hM : m ≤ M)
 (k : ∀ p u, m ^ 2 * g₁.inner p u u ≤ g₂.inner p u u)
 (l : ∀ p u, g₂.inner p u u ≤ M ^ 2 * g₁.inner p u u) :
 kN g₁ g₂ (dRf I2 S ∞) (M/m):=by
 refine⟨(one_le_div q).mpr hM,fun p u v hu n b=>?_⟩
 have c:∀ w:TSp I2 p,mfderiv I2 I2 (dRf I2 S ∞) p w=w:=fun w=>by
  change mfderiv I2 I2 (id:S→S) p w=w;rw[mfderiv_id];rfl
 change g₂.inner p _ _≤(M/m)*√(g₂.inner p _ _*g₂.inner p _ _-g₂.inner p _ _^2);rw[c u,c v]
 have a:∀(g:qB S) (x y:ℝ),g.inner p (x•u+y•v) (x•u+y•v) =
  g.inner p u u*x^2+2*g.inner p u v*x*y+g.inner p v v*y^2:=fun g x y=>by
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,g.symm p v u];ring
 refine jL q hM (fun x y f=>?_) (fun x y f=>?_)
 · have h:=l p (x•u+y•v);rw[a g₁,a g₂,hu,n,b] at h;nlinarith
 · have h:=k p (x•u+y•v);rw[a g₁,a g₂,hu,n,b] at h;nlinarith
private lemma vn {S : Type} [TpS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) (p : S) {r : ℝ}
 (c : cBl (chartAt E2 p p) r ⊆ (chartAt E2 p).target) :
 let e:=chartAt E2 p
 let Q:E2×E2 → ℝ:=fun a=>g.inner (e.symm a.1)
  (mfderiv I2 I2 e.symm a.1 a.2) (mfderiv I2 I2 e.symm a.1 a.2)
 ContinuousOn Q (cBl (e p) r×ˢsphere (0:E2) 1) ∧
 ∀ a∈cBl (e p) r×ˢsphere (0:E2) 1,0<Q a:=by
 intro e Q;have he:=sMA (I:=I2) (n:=∞) (cMA E2 p)
 refine⟨(cFS (s:=univ) fun i _ =>
  cFS (s:=univ) fun j _ =>(((((proj i:E2 →L[ℝ] ℝ).continuous.comp cf2).mul
    ((proj j:E2 →L[ℝ] ℝ).continuous.comp cf2)).continuousOn).mul
    ((g.smooth e (cMA E2 p) i j).continuousOn.comp cf1.continuousOn
     fun a h=>c h.1))).congr fun⟨x,v⟩ _=>?_,fun⟨x,v⟩ hxv=>g.pos _ _ fun y=>?_⟩
 · change g.inner (e.symm x) (mfderiv I2 I2 e.symm x v) (mfderiv I2 I2 e.symm x v) =
    ∑ i:Fin 2,∑ j:Fin 2,v i*v j*g.inner (e.symm x) (mfderiv I2 I2 e.symm x (eSg i 1))
     (mfderiv I2 I2 e.symm x (eSg j 1))
   rw[kW (mfderiv I2 I2 e.symm x) v]
   simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
    sum_univ_two];ring
 · have b:=c hxv.1
   have l:e∘e.symm =ᶠ[𝓝 x] id :=evM (e.open_target.mem_nhds b) fun _ q=>e.right_inv q
   have f:=dFL (l.mfderiv_eq.symm.trans (mfderiv_comp x
    ((cMx he (e.map_target b)).mdifferentiableAt qe)
    ((cSM he b).mdifferentiableAt qe))) v
   rw[mfderiv_id] at f;change v=mfderiv I2 I2 e (e.symm x) (mfderiv I2 I2 e.symm x v) at f
   have m:(mfderiv I2 I2 e.symm x) v=0:=y;have k:v=0:=by rw[m,map_zero] at f;exact f
   simpa[k] using mSN.mp hxv.2
private lemma kE {S : Type} [TpS S] [CpS S]
 [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S] (f k : qB S) :
 ∃ m M:ℝ,0<m∧m≤M ∧(∀ p u,m^2*f.inner p u u≤k.inner p u u) ∧
  (∀ p u,k.inner p u u≤M^2*f.inner p u u):=by
 have ad:∀ q:S,∃ U∈𝓝 q,∃ c C:ℝ,0<c∧c≤C∧∀ p∈U,∀ u,
  c*f.inner p u u≤k.inner p u u∧k.inner p u u≤C*f.inner p u u:=fun q=>by
  let e:=chartAt E2 q;have X:=mCS E2 q;have he:=sMA (I:=I2) (n:=∞) (cMA E2 q)
  obtain⟨r,hr,hb⟩:=oMp.mp e.open_target (e q) (e.map_source X)
  have Y:cBl (e q) (r/2)⊆e.target :=(cBB (half_lt_self hr)).trans hb
  let K_:=cBl (e q) (r/2)×ˢsphere (0:E2) 1
  have ak:IsCompact K_:=(iCB _ _).prod (isCompact_sphere _ _)
  have O:K_.Nonempty:=⟨(e q,e2 1 0),mCB (half_pos hr).le,by simp[zF]⟩
  let Q:qB S→E2×E2→ℝ:=fun g P=>g.inner (e.symm P.1)
   (mfderiv I2 I2 e.symm P.1 P.2) (mfderiv I2 I2 e.symm P.1 P.2)
  obtain⟨au,E⟩:=vn f q Y;obtain⟨ar,ao⟩:=vn k q Y
  have af:ContinuousOn (fun P=>Q k P/Q f P) K_:=ar.div au fun _ h=>(E _ h).ne'
  obtain⟨a,ha,N⟩:=ak.exists_isMinOn O af;obtain⟨b,av,ac⟩:=ak.exists_isMaxOn O af
  refine⟨e.symm '' ball (e q) (r/2),?_,Q k a/Q f a,Q k b/Q f b,div_pos (ao a ha) (E a ha),N av,?_⟩
  · filter_upwards[(e.continuousAt X).preimage_mem_nhds (bNh _ (half_pos hr)),
     e.open_source.mem_nhds X] with z hz hs using⟨e z,hz,e.left_inv hs⟩
  · rintro _ ⟨x,hx,rfl⟩ u;have y:=Y (bCB hx);let v:E2:=mfderiv I2 I2 e (e.symm x) u
    have hu:u=mfderiv I2 I2 e.symm x v:=by
     have ap:e.symm∘e =ᶠ[𝓝 (e.symm x)] id :=
      evM (e.open_source.mem_nhds (e.map_target y)) fun _ hy=>e.left_inv hy
     have h:=dFL (ap.mfderiv_eq.symm.trans (mfderiv_comp (e.symm x)
      ((cSM he ((e.right_inv y).symm▸y)).mdifferentiableAt qe)
      ((cMx he (e.map_target y)).mdifferentiableAt qe))) u
     rw[mfderiv_id] at h;change u=mfderiv I2 I2 e.symm (e (e.symm x)) v at h;rwa[e.right_inv y] at h
    by_cases hv:v=0
    · have am:u=0:=by rw[hu,hv];exact map_zero _
      rw[am];simp
    have hn:=norm_pos_iff.mpr hv;let w:E2:=‖v‖⁻¹•v
    have B:(x,w)∈K_:=⟨bCB hx,by simp[w,norm_smul,iMC hn.ne']⟩
    have ae:∀ g:qB S,g.inner (e.symm x) u u=‖v‖ ^ 2*Q g (x,w):=fun g=>by
     have:u=‖v‖ • mfderiv I2 I2 e.symm x w:=by
      have al:(v:TSp I2 x)=‖v‖ • (w:TSp I2 x):=by simp[w,hn.ne']
      exact hu.trans ((cAg (mfderiv I2 I2 e.symm x) al).trans ((mfderiv I2 I2 e.symm x).map_smul _
       _))
     dsimp only[Q];rw[this];simp only[map_smul,lSA,smul_eq_mul];ring
    rw[ae f,ae k];have hlo:=(le_div_iff₀ (E _ B)).mp (N B);have hhi:=(div_le_iff₀ (E _ B)).mp (ac B)
    exact⟨by nlinarith[sqN ‖v‖],by nlinarith[sqN ‖v‖]⟩
 choose U hU c C hc aq hbd using ad
 choose V aj aw an using fun q=>mem_nhds_iff.mp (hU q)
 obtain⟨F,hF⟩:=isCompact_univ.elim_finite_subcover V aw fun q _=>Set.mem_iUnion.mpr ⟨q,an q⟩
 obtain⟨ab⟩:Nonempty S:=inferInstance;obtain⟨G,l,_⟩:=mem_iUnion₂.mp (hF (mem_univ ab))
 have s:F.Nonempty:=⟨G,l⟩;have aa:0<F.inf' s c:=(Finset.lt_inf'_iff s).mpr fun q _=>hc q
 have ai:F.inf' s c≤F.sup' s C :=(Finset.inf'_le c l).trans ((aq G).trans (Finset.le_sup' C l))
 refine⟨√(F.inf' s c),√(F.sup' s C),sqrt_pos.mpr aa,srL ai,fun p u=>?_,fun p u=>?_⟩ <;>
  obtain⟨q,ag,ah⟩:=mem_iUnion₂.mp (hF (mem_univ p))
 · rw[sq_sqrt aa.le];exact(mlR (Finset.inf'_le c ag) (kQ f p u)).trans (hbd q p (aj q ah) u).1
 · rw[sq_sqrt (aa.le.trans ai)]
   exact(hbd q p (aj q ah) u).2.trans (mlR (Finset.le_sup' C ag) (kQ f p u))
private lemma q6 {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S]
 (ori : vb S) (b a : qB S) :
 {r:ℝ | ∃(φ:Dif I2 I2 S S ∞) (g:ℝ),zO ori φ∧x0 φ∧kN b a φ g∧r=log g}.Nonempty:=by
 obtain⟨m,M,h,hM,c,f⟩:=kE b a;exact⟨log (M/m),dRf I2 S ∞,M/m,zk ori,xI,zH h hM c f,rfl⟩
private lemma xH {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S]
 (ori : vb S) (b a : qB S) :
 {r:ℝ | ∃(φ:Dif I2 I2 S S ∞) (c:ℝ),zO ori φ∧kN b a φ c∧r=log c}.Nonempty :=
 let ⟨r,φ,c,ho,_,hqc,hr⟩:=q6 ori b a;⟨r,φ,c,ho,hqc,hr⟩
private lemma zW {S : Type} [TpS S] [ChS E2 S]
 (ori : vb S) (b a : qB S) : 0 ≤ zr ori b a :=
 mlN (by norm_num) (sInf_nonneg fun _ ⟨_,_,_,c,f⟩=>f▸log_nonneg c.1)
private lemma zy {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S]
 (ori : vb S) (b a : qB S) : zr ori b a ≤ ze ori b a :=
 mlL (csInf_le_csInf ⟨0,fun _ ⟨_,_,_,c,f⟩=>f▸log_nonneg c.1⟩
   (q6 ori b a) fun _ ⟨φ,g,ho,_,c,f⟩=>⟨φ,g,ho,c,f⟩)
  (by norm_num)
private lemma xx {S : Type} [TpS S] [ChS E2 S]
 (ori : vb S) {g₁ g₂ : qB S} {φ : Dif I2 I2 S S ∞} {b : ℝ}
 (ho : zO ori φ) (f : x0 φ) (a : kN g₁ g₂ φ b) :
 ze ori g₁ g₂≤(1/2)*log b :=
 mlL (csInf_le ⟨0,fun _ ⟨_,_,_,_,h,c⟩=>c▸log_nonneg h.1⟩ ⟨φ,b,ho,f,a,rfl⟩) (by norm_num)
private lemma vK {S : Type} [TpS S] [ChS E2 S]
 (ori : vb S) {g₁ g₂ : qB S} {φ : Dif I2 I2 S S ∞} {b : ℝ}
 (ho : zO ori φ) (a : kN g₁ g₂ φ b) :
 zr ori g₁ g₂≤(1/2)*log b :=
 mlL (csInf_le ⟨0,fun _ ⟨_,_,_,h,c⟩=>c▸log_nonneg h.1⟩ ⟨φ,b,ho,a,rfl⟩) (by norm_num)
private lemma xW {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S]
 (ori : vb S) {b a : qB S} {c : ℝ} (g : 1 ≤ c)
 (h : ∀ (φ : Dif I2 I2 S S ∞) (f : ℝ), zO ori φ → kN b a φ f → c ≤ f) :
 (1/2)*log c≤zr ori b a :=
 mlL (le_csInf (xH ori b a) fun _ ⟨φ,f,ho,k,l⟩ =>l▸log_le_log (by linarith) (h φ f ho k))
  (by norm_num)
private lemma jo {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S]
 (ori : vb S) {b a : qB S} {c : ℝ} (g : 1 ≤ c)
 (h : ∀ (φ : Dif I2 I2 S S ∞) (f : ℝ), zO ori φ → x0 φ → kN b a φ f → c ≤ f) :
 (1/2)*log c≤ze ori b a :=
 mlL (le_csInf (q6 ori b a) fun _ ⟨φ,f,ho,m,k,l⟩ =>l▸log_le_log (by linarith) (h φ f ho m k))
  (by norm_num)
private lemma kv {S : Type} [TpS S] [ChS E2 S]
 {f c : qB S} {φ : Dif I2 I2 S S ∞} {K_ : ℝ} (h : kN f c φ K_) :
 kN c f φ.symm K_:=by
 refine⟨h.1,fun q u' v' af ae U=>?_⟩
 let p:=φ.symm q;have E:φ p=q:=φ.apply_symm_apply q;let u:TSp I2 p:=mfderiv I2 I2 φ.symm q u'
 let v:TSp I2 p:=mfderiv I2 I2 φ.symm q v';let L:=mfderiv I2 I2 φ p
 let Q:∀{a b:S},a=b→TSp I2 a→TSp I2 b:=fun he z=>he▸z
 have X:∀ w':TSp I2 q,Q E (L (mfderiv I2 I2 φ.symm q w'))=w' :=
  fun w'=>by
   have hc:=dFL (mfderiv_comp q (φ.mdifferentiable qe p) (φ.symm.mdifferentiable qe q)) w'
   have h2:∀{f1 f2:S→S} (_:f1=f2) (he:f1 q=f2 q),
    Q he (mfderiv I2 I2 f1 q w')=mfderiv I2 I2 f2 q w':=by
    rintro _ _ rfl _;rfl
   exact(cAg (Q E) hc.symm).trans ((h2 (funext φ.apply_symm_apply) E).trans (by
     change mfderiv I2 I2 (id:S→S) q w'=w';rw[mfderiv_id];rfl))
 have ab:∀(a b:ℝ),Q E (L (a•u+b•v))=a•u'+b•v':=fun a b=>by
  rw[map_add,map_smul,map_smul]
  exact((by
   rintro _ _ rfl _ _ _ _;rfl:∀{x y:S} (he:x=y) (a b:ℝ)
   (l k:TSp I2 x),Q he (a•l+b•k)=a•Q he l+b•Q he k)
   E a b _ _).trans (by rw[X u',X v'])
 have ag:∀ l k,c.inner (φ p) l k=c.inner q (Q E l) (Q E k) :=
  (by
   rintro _ _ rfl _ _;rfl:∀{x y:S} (he:x=y) l k,
   c.inner x l k=c.inner y (Q he l) (Q he k)) E
 have M:∀(g:qB S) (z:S) (s r:TSp I2 z) (n t1 m t2:ℝ),
  g.inner z (n•s+t1•r) (m•s+t2•r)=n*m*g.inner z s s +
   (n*t2+t1*m)*g.inner z s r+t1*t2*g.inner z r r:=fun g z s r n t1 m t2=>by
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,g.symm z r s];ring
 have Y:∀ a b:ℝ,a•u+b•v=0→a=0∧b=0:=fun a b ak=>by
  have h1:a•u'+b•v'=0:=(ab a b).symm.trans (by
   rw[ak,map_zero];exact(by
    rintro _ _ rfl;rfl:∀{x y:S} (he:x=y),
    Q he (0:TSp I2 x)=0) E)
  have h2:=cAg (fun w=>c.inner q w u') h1;have h3:=cAg (fun w=>c.inner q w v') h1
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
   map_zero,LinearMap.zero_apply,af,ae,U,(c.symm q v' u').trans U] at h2 h3
  exact⟨by linarith,by linarith⟩
 let A:=f.inner p u u;let B:=f.inner p v v;let C:=f.inner p u v
 have V:0<A:=f.pos p u fun h0=>one_ne_zero (Y 1 0 (by simp[h0])).1
 have aa:0<A*B-C ^ 2:=jP f p Y;let J:=√(A*B-C ^ 2);have P:0<J:=sqrt_pos.mpr aa
 let rA:=√A;have F:0 < rA:=sqrt_pos.mpr V;have al:J^2=A*B-C ^ 2:=sq_sqrt aa.le
 have G:rA^2=A:=sq_sqrt V.le;let O:=(-(C*(rA*J)⁻¹))•u+(A*(rA*J)⁻¹)•v;let N:=rA⁻¹•u+(0:ℝ)•v
 have ah:=h.2 p O N
  ((M f p u v _ _ _ _).trans (by change _*A+_*C+_*B=1;field_simp[F.ne',P.ne'];rw[G,al];ring))
  ((M f p u v _ _ _ _).trans (by change _*A+_*C+_*B=1;field_simp[F.ne'];linarith))
  ((M f p u v _ _ _ _).trans (by change _*A+_*C+_*B=0;ring))
 have ac:∀ n t1 m t2,c.inner (φ p) (L (n•u+t1•v)) (L (m•u+t2•v)) =
  n*m+t1*t2:=fun n t1 m t2=>(ag _ _).trans (by
  rw[ab,ab,M,af,ae,U];ring)
 have aj:c.inner (φ p) (L O) (L O)=(A^2+C ^ 2)/(A*J^2) :=
  (ac _ _ _ _).trans (by field_simp[F.ne',P.ne'];rw[G];ring)
 have ai:c.inner (φ p) (L N) (L N)=A⁻¹ :=(ac _ _ _ _).trans (by field_simp[F.ne'];rw[G];ring)
 have ad:c.inner (φ p) (L O) (L N)=-C/(A*J) :=
  (ac _ _ _ _).trans (by field_simp[F.ne',P.ne'];rw[G];ring)
 rw[aj,ai,ad,show(A^2+C ^ 2)/(A*J^2)*A⁻¹-(-C/(A*J))^2=J⁻¹^2 by
  field_simp[V.ne',P.ne'];ring,sqrt_sq (inv_nonneg.mpr P.le),
  div_le_iff₀ (by positivity)] at ah
 have:K_*J⁻¹*(A*J^2)=K_*(A*J):=by field_simp[P.ne']
 exact le_of_mul_le_mul_right (by linarith[sqN C]) V
private lemma jc {S : Type} [TpS S] [CpS S] [CnS S] [ChS E2 S] [IsManifold I2 ∞ S]
 (ori : vb S) (g : qB S) (b : ℕ → qB S) (l : ℕ → ℝ)
 (s : Tendsto l atTop (𝓝 0))
 (hbd : ∀ m p u, (1 - l m) ^ 2 * g.inner p u u ≤ (b m).inner p u u ∧
  (b m).inner p u u ≤ (1 + l m) ^ 2 * g.inner p u u) :
 TendstoUniformly (fun m (f:S×S)=>ql (b m) f.1 f.2) (fun f:S×S=>ql g f.1 f.2) atTop ∧
 Tendsto (fun m=>ze ori (b m) g) atTop (𝓝 0) ∧
 Tendsto (fun m=>zr ori (b m) g) atTop (𝓝 0):=by
 have n:∀ c:ℝ,0<c→∀ᶠ m in atTop,|l m| < c:=fun c hc=>by
  have hn:=s.norm;simp only[norm_zero,norm_eq_abs] at hn;exact hn.eventually (gt_mem_nhds hc)
 have h:∀ᶠ m in atTop,|l m| < 1/2:=n (1/2) (by norm_num);have q:∀ᶠ m in atTop,0≤l m:=by
  obtain⟨a⟩:Nonempty S:=inferInstance;let e:=chartAt E2 a;have F:a∈e.source:=mCS E2 a
  let k:TSp I2 a :=mfderiv I2 I2 e.symm (e a) (eSg 0 1);have B:k≠0:=fun h0=>by
   have V:e∘e.symm =ᶠ[𝓝 (e a)] id:=by
    filter_upwards[e.open_target.mem_nhds (e.map_source F)] with y hy;exact e.right_inv hy
   have h1:=cAg (fun L=>L (eSg (0:Fin 2) (1:ℝ))) (V.mfderiv_eq.symm.trans (mfderiv_comp (e a)
     ((cMx (cMM (I:=I2) a) (e.map_target (e.map_source F))).mdifferentiableAt qe)
     (((cMO (cMM (I:=I2) a)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source F))).mdifferentiableAt qe)))
   rw[mfderiv_id] at h1
   change eSg 0 (1:ℝ) =mfderiv I2 I2 e (e.symm (e a)) (mfderiv I2 I2 e.symm (e a) (eSg 0 1)) at h1
   have Y:(mfderiv I2 I2 e.symm (e a)) (eSg 0 1)=0:=h0
   have aa:eSg (0:Fin 2) (1:ℝ)=0 :=h1.trans ((cAg (mfderiv I2 I2 e (e.symm (e a))) Y).trans
     (mfderiv I2 I2 e (e.symm (e a))).map_zero)
   have hc:=cAg (fun w:E2=>w 0) aa;simp at hc
  have X:0<g.inner a k k:=g.pos a k B;filter_upwards[h] with m _
  have hsq:=le_of_mul_le_mul_right ((hbd m a k).1.trans (hbd m a k).2) X;linarith
 have E:TendstoUniformly (fun m (f:S×S)=>ql (b m) f.1 f.2) (fun f:S×S=>ql g f.1 f.2) atTop:=by
  obtain⟨D,hD0,hD⟩:=wK g;rw[tendstoUniformly_iff];intro δ hδ;have P:0<D+1:=by linarith
  filter_upwards[h,q,n (δ/(D+1)) (div_pos hδ P)] with m hm U G f
  have O:=abs_lt.mp hm
  have hhi:ql (b m) f.1 f.2≤(1+l m)*ql g f.1 f.2 :=vY (by linarith) (fun p u=>(hbd m p u).2) f.1 f.2
  have hlo:(1-l m)*ql g f.1 f.2≤ql (b m) f.1 f.2:=by
   have hp:0<1-l m:=by linarith
   exact(le_inv_mul_iff₀ hp).mp (vY (inv_nonneg.mpr hp.le) (fun p u=>by
    rw[inv_pow];exact(le_inv_mul_iff₀ (sq_pos_of_pos hp)).mpr (hbd m p u).1) f.1 f.2)
  have ab:l m*ql g f.1 f.2<δ :=(mul_le_mul (le_abs_self _) (by linarith[hD f.1 f.2])
    (kl g f.1 f.2) (aNn _)).trans_lt ((lt_div_iff₀ P).mp G)
  rw[rDE,abs_lt];exact⟨by linarith,by linarith⟩
 have r:Tendsto (fun m=>ze ori (b m) g) atTop (𝓝 0):=by
  have M:Tendsto (fun m=>(1+l m)/(1-l m)) atTop (𝓝 1):=by
   have h1:=(tcN (x:=(1:ℝ)).add s).div (tcN (x:=(1:ℝ)).sub s) (by norm_num:(1:ℝ)-0≠0)
   rwa[add_zero,sub_zero,div_one] at h1
  have z:Tendsto (fun m=>(1/2)*log ((1+l m)/(1-l m))) atTop (𝓝 0):=by
   have N:Tendsto (fun m=>log ((1+l m)/(1-l m))) atTop (𝓝 0):=by
    have h1:=(Real.continuousAt_log one_ne_zero).tendsto.comp M;rwa[log_one] at h1
   have h2:=N.const_mul ((1:ℝ)/2);rwa[mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tcN z (eFA fun m=>(zW ori (b m) g).trans
    (zy ori (b m) g)) ?_
  filter_upwards[h,q] with m hm U
  have O:=abs_lt.mp hm;have Q:kN (b m) g (dRf I2 S ∞) ((1+l m)/(1-l m)):=by
   simpa using kv (zH (by linarith) (by linarith) (fun p u=>(hbd m p u).1) (fun p u=>(hbd m p u).2))
  exact xx ori (zk ori) xI Q
 exact⟨E,r,squeeze_zero (fun m=>zW ori (b m) g) (fun m=>zy ori (b m) g) r⟩
private def qa (a b : ℤ) : E2 := e2 (a : ℝ) (b : ℝ)
private def xC (v : E2) : Prop := ∃ a b : ℤ, v = qa a b
private lemma yf {u v : E2} (hu : xC u) (f : xC v) : xC (u + v) := by
 rcases hu with ⟨a,b,rfl⟩;rcases f with ⟨c,d,rfl⟩
 exact⟨a+c,b+d,qf (by simp[qa]) (by simp[qa])⟩
private lemma ye {u : E2} (hu : xC u) : xC (-u) := by
 rcases hu with ⟨a,b,rfl⟩
 exact⟨-a,-b,qf (by simp[qa]) (by simp[qa])⟩
private lemma wm {u v : E2} (hu : xC u) (a : xC v) : xC (u - v) := sub_eq_add_neg u v▸yf hu (ye a)
private lemma xP {v : E2} (f : xC v) (hn : ‖v‖ < 1) : v = 0 := by
 rcases f with ⟨a,b,rfl⟩;have c:(a:ℝ)^2+(b:ℝ)^2<1:=by
  have h:‖qa a b‖ ^ 2=(a:ℝ)^2+(b:ℝ)^2:=by simpa[qa] using qJ (qa a b)
  nlinarith[nNg (qa a b)]
 have ha:a=0:=by
  have h:(a:ℤ)^2<1:=by exact_mod_cast (show(a:ℝ)^2<1 by linarith[sqN (b:ℝ)])
  nlinarith
 have hb:b=0:=by
  have h:(b:ℤ)^2<1:=by exact_mod_cast (show(b:ℝ)^2<1 by linarith[sqN (a:ℝ)])
  nlinarith
 subst ha hb;exact qf (by simp[qa]) (by simp[qa])
private lemma qh {x y : E2} : qd x = qd y ↔ xC (x - y) :=
 ⟨Quotient.exact,fun h => @qSd E2 k3 x y h⟩
private lemma q5 (x : E2) (a b : ℤ) : qd (x + qa a b) = qd x := qh.mpr ⟨a,b,by simp⟩
private lemma wz (c : E2) : InjOn qd (ball c (1 / 2)) :=
 fun x k y g h=>by
  have f:‖x-c‖ < 1/2:=by simpa[dEq] using k
  have b:‖y-c‖ < 1/2:=by simpa[dEq] using g
  have a:‖x-y‖ < 1:=by
   calc ‖x-y‖=‖(x-c)-(y-c)‖:=by congr 1;abel
    _≤‖x-c‖ + ‖y-c‖:=norm_sub_le _ _
    _ < 1:=by linarith
  exact sub_eq_zero.mp (xP (qh.mp h) a)
private lemma xk : IsOpenMap qd := fun U hU => by
 rw[isOpen_coinduced];have heq:qd ⁻¹' (qd '' U) = ⋃ p:ℤ×ℤ,(fun x=>x-qa p.1 p.2) ⁻¹' U:=by
  ext x;simp only[mem_preimage,mem_image,mem_iUnion];refine⟨?_,?_⟩
  · rintro⟨y,f,he⟩;obtain⟨a,b,c⟩:=qh.mp he.symm
    exact⟨(a,b),by convert f using 1;exact eq_of_sub_eq_zero (by rw[←c];abel)⟩
  · rintro⟨⟨a,b⟩,hx⟩;exact⟨x-qa a b,hx,qh.mpr ⟨-a,-b,qf (by simp[qa]) (by simp[qa])⟩⟩
 change IsOpen (qd ⁻¹' (qd '' U));rw[heq];exact isOpen_iUnion fun _=>hU.preimage (ci0.sub cc0)
private lemma jt (v : E2) :
 ∃ a b:ℤ,|v 0-(a:ℝ)| ≤ 1/2∧|v 1-(b:ℝ)| ≤ 1/2 :=
 ⟨round (v 0),round (v 1),abs_sub_round _,abs_sub_round _⟩
private instance : CpS qr := ⟨by
 refine((iCB (0:E2) 1).image cqm).of_isClosed_subset isClosed_univ fun q _=>?_
 obtain⟨x,rfl⟩:=qRp q;obtain⟨a,b,ha,hb⟩:=jt x
 refine⟨x-qa a b,?_,qh.mpr ⟨-a,-b,qf (by simp[qa]) (by simp[qa])⟩⟩
 rw[mem_closedBall_zero_iff,zF];refine Real.sqrt_le_one.mpr ?_
 simp only[pSA,qa,cons_val_zero,cons_val_one]
 nlinarith[sq_abs (x 0-a),sq_abs (x 1-b),aNn (x 0-a),aNn (x 1-b)]⟩
private instance : CnS qr := {
  toNonempty:=⟨qd 0⟩
  isPreconnected_univ:=by
   have hu:(qd '' Set.univ:Set qr)=Set.univ :=Set.eq_univ_iff_forall.mpr fun q =>
     let ⟨x,hx⟩:=qRp q;⟨x,mem_univ x,hx⟩
   rw[←hu];exact isPreconnected_univ.image qd continuous_quot_mk.continuousOn }
private instance : T2Space qr:=⟨fun p q s=>by
 obtain⟨x,rfl⟩:=qRp p;obtain⟨y,rfl⟩:=qRp q;obtain⟨a,b,ha,hb⟩:=jt (x-y);simp only[pSA] at ha hb
 have g:0<‖x-y-qa a b‖:=norm_pos_iff.mpr fun Q =>s (qh.mpr ⟨a,b,sub_eq_zero.mp Q⟩)
 let r:=min (1/4) (‖x-y-qa a b‖ / 2);have M:0 < r:=lt_min (by norm_num) (half_pos g)
 have h:∀ c d:ℤ,2*r≤‖x-y-qa c d‖:=fun c d=>by
  by_cases f:c=a∧d=b
  · rcases f with ⟨rfl,rfl⟩;linarith[min_le_right (1/4) (‖x-y-qa c d‖ / 2)]
  · have N:‖x-y-qa c d‖ ^ 2 =(x 0-y 0-c)^2+(x 1-y 1-d)^2:=by simpa[qa] using qJ (x-y-qa c d)
    have P:(1:ℝ)/2≤‖x-y-qa c d‖:=by
     rcases not_and_or.mp f with E | z
     · have B:(1:ℝ)≤|(a:ℝ)-c|:=by exact_mod_cast one_le_abs (sub_ne_zero.mpr (nSy E))
       have h1:=abs_sub_abs_le_abs_sub ((a:ℝ)-c) (-(x 0-y 0-a))
       rw[abs_neg,show(a:ℝ)-c - -(x 0-y 0-a)=x 0-y 0-c by ring] at h1
       have h2:(1:ℝ)/2≤|x 0-y 0-c|:=by linarith
       nlinarith[sq_abs (x 0-y 0-c),sqN (x 1-y 1-d),nNg (x-y-qa c d)]
     · have B:(1:ℝ)≤|(b:ℝ)-d|:=by exact_mod_cast one_le_abs (sub_ne_zero.mpr (nSy z))
       have h1:=abs_sub_abs_le_abs_sub ((b:ℝ)-d) (-(x 1-y 1-b))
       rw[abs_neg,show(b:ℝ)-d - -(x 1-y 1-b)=x 1-y 1-d by ring] at h1
       have h2:(1:ℝ)/2≤|x 1-y 1-d|:=by linarith
       nlinarith[sq_abs (x 1-y 1-d),sqN (x 0-y 0-c),nNg (x-y-qa c d)]
    linarith[min_le_left (1/4) (‖x-y-qa a b‖ / 2)]
 refine⟨qd '' ball x r,qd '' ball y r,xk _ iOB,xk _ iOB,⟨x,mBS M,rfl⟩,⟨y,mBS M,rfl⟩,
  disjoint_left.mpr ?_⟩
 rintro _ ⟨l,n,rfl⟩ ⟨k,m,he⟩;obtain⟨c,d,f⟩:=qh.mp he.symm;have G:‖l-x‖ < r:=by simpa[dEq] using n
 have F:‖k-y‖ < r:=by simpa[dEq] using m
 have O:‖x-y-qa c d‖ < 2*r:=by
  calc ‖x-y-qa c d‖=‖(x-l)+(k-y)‖:=by congr 1;rw[←f];abel
   _≤‖x-l‖ + ‖k-y‖:=norm_add_le _ _
   _=‖l-x‖ + ‖k-y‖:=by rw[norm_sub_rev]
   _ < 2*r:=by linarith
 linarith[h c d]⟩
private def q4 (c : E2) : OPH qr E2 :=
 let s:Set E2:=ball c (1/4);have a:InjOn qd s :=(wz c).mono (bSB (by norm_num))
 {
  toFun:=invFunOn qd s
  invFun:=qd
  source:=qd '' s
  target:=s
  map_source':=by rintro _ ⟨x,b,rfl⟩;rwa[a.leftInvOn_invFunOn b]
  map_target':=fun x b=>⟨x,b,rfl⟩
  left_inv':=by rintro _ ⟨x,b,rfl⟩;exact cAg qd (a.leftInvOn_invFunOn b)
  right_inv':=fun _ b=>a.leftInvOn_invFunOn b
  open_source:=xk s iOB
  open_target:=iOB
  continuousOn_toFun:=by
   rintro _ ⟨x,b,rfl⟩ U hU;rw[a.leftInvOn_invFunOn b] at hU
   obtain⟨V,g,k,h⟩:=mem_nhds_iff.mp (inter_mem hU (iOB.mem_nhds b))
   refine mem_nhdsWithin_of_mem_nhds (mem_of_superset ((xk V k).mem_nhds ⟨x,h,rfl⟩) ?_)
   rintro _ ⟨y,f,rfl⟩;change invFunOn qd s (qd y)∈U;rw[a.leftInvOn_invFunOn (g f).2];exact(g f).1
  continuousOn_invFun:=continuous_quot_mk.continuousOn }
private lemma z1 (c x : E2) (a : x ∈ ball c (1 / 4)) :
 q4 c (qd x)=x :=
 (q4 c).right_inv a
private instance instChartedTor2 : ChS E2 qr where
 atlas:=Set.range q4
 chartAt q:=q4 q.out
 mem_chart_source q:=⟨q.out,mBS (by norm_num),Quotient.out_eq q⟩
 chart_mem_atlas q:=⟨q.out,rfl⟩
private instance instManifoldTor2 : IsManifold I2 ∞ qr := by
 refine isManifold_of_contDiffOn I2 ∞ qr ?_
 rintro _ _ ⟨l,rfl⟩ ⟨c,rfl⟩ x hx;obtain⟨z,m,f⟩:qd x∈(q4 c).source:=hx.1.2;obtain⟨a,b,k⟩:=qh.mp f
 have g:z=x+qa a b:=eq_of_sub_eq_zero (by rw[←k];abel);have h:∀ᶠ y in 𝓝 x,q4 c (qd y)=y+qa a b:=by
  filter_upwards[(ci0.add cc0).continuousAt.preimage_mem_nhds
   (iOB.mem_nhds (g▸m))] with y p
  rw[←q5 y a b];exact z1 c (y+qa a b) p
 exact(((cdi (n:=∞)).add cd0).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt
private lemma zm : ContMDiff I2 I2 ∞ qd := fun x => by
 let e:=chartAt E2 (qd x);obtain⟨c,f⟩:∃ c,q4 c=e:=cMA E2 (qd x);have g:e=q4 c:=f.symm
 rw[contMDiffAt_iff];refine⟨continuous_quot_mk.continuousAt,?_⟩
 obtain⟨z,p,h⟩:qd x∈(q4 c).source:=g▸mCS E2 (qd x);obtain⟨a,b,m⟩:=qh.mp h
 have k:z=x+qa a b:=eq_of_sub_eq_zero (by rw[←m];abel)
 have l:(extChartAt I2 (qd x)∘qd) =ᶠ[𝓝 x] fun y=>y+qa a b:=by
  filter_upwards[(ci0.add cc0).continuousAt.preimage_mem_nhds
   (iOB.mem_nhds (k▸p))] with y q
  change e (qd y)=y+qa a b;rw[g,←q5 y a b];exact z1 c (y+qa a b) q
 exact(((cdi (n:=∞)).add cd0).contDiffAt.congr_of_eventuallyEq l).contDiffWithinAt
private lemma xi (x v : E2) : mfderiv I2 I2 qd x v = v := by
 let e:=chartAt E2 (qd x);obtain⟨c,f⟩:∃ c,q4 c=e:=cMA E2 (qd x);have h:e=q4 c:=f.symm
 obtain⟨z,E,k⟩:qd x∈(q4 c).source:=h▸mCS E2 (qd x);obtain⟨a,b,r⟩:=qh.mp k
 have l:z=x+qa a b:=eq_of_sub_eq_zero (by rw[←r];abel);have q:(e∘qd) =ᶠ[𝓝 x] fun y=>y+qa a b:=by
  filter_upwards[(ci0.add cc0).continuousAt.preimage_mem_nhds
   (iOB.mem_nhds (l▸E))] with y F
  dsimp only[comp_apply];rw[h,←q5 y a b];exact z1 c (y+qa a b) F
 have n:MDifferentiableAt I2 I2 qd x:=zm.mdifferentiable qe x
 have g:mfderiv I2 I2 qd x v=fderivWithin ℝ (e∘qd) Set.univ x v:=by
  have p:mfderiv I2 I2 qd x =fderivWithin ℝ (writtenInExtChartAt I2 I2 x qd) (Set.range I2)
    (extChartAt I2 x x):=if_pos n
  have s:=cAg (fun T=>T v) p;have B:mfderiv I2 I2 qd x v =
   fderiv ℝ (e∘qd) x v:=by
   have G:writtenInExtChartAt I2 I2 x qd=e∘qd :=
    funext fun y=>by simp[writtenInExtChartAt,extChartAt,chartAt_self_eq,e]
   have m:extChartAt I2 x x=x:=by simp[extChartAt,chartAt_self_eq]
   have M:Set.range I2=Set.univ:=by simp
   rw[G,m,M,fderivWithin_univ] at s;exact s
  rwa[fderivWithin_univ]
 rw[g,fderivWithin_univ,q.fderiv_eq];have hd:HasFDerivAt (fun y:E2=>y+qa a b) (cId ℝ E2) x:=by
  simpa using(hasFDerivAt_id x).add_const (qa a b)
 rw[hd.fderiv];rfl
private lemma zg (c x v : E2) :
 mfderiv I2 I2 (q4 c).symm x v=v:=xi x v
private lemma xX {c : ℝ → E2} (a : ContDiff ℝ ∞ c) (t : ℝ) :
 mfderiv I1 I2 (qd∘c) t (1:ℝ)=deriv c t:=by
 have h1:=cAg (fun L=>L (1:ℝ)) (mfderiv_comp t (zm.mdifferentiable qe (c t))
   ((contMDiff_iff_contDiff.mpr a).mdifferentiable qe t))
 refine h1.trans ((xi (c t) _).trans ?_)
 rw[mfderiv_eq_fderiv];exact(a.differentiable qe t).hasFDerivAt.hasDerivAt.deriv.symm
private lemma kG (c : E2) {q : qr} (a : q ∈ (q4 c).source) :
 ContMDiffAt I2 I2 ∞ (q4 c) q :=
 cMx (sMA (I := I2) (⟨c,rfl⟩:q4 c∈atlas E2 qr)) a
private def wj : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ where
 toFun u :={
   toFun:=fun v=>u 0*v 1-u 1*v 0
   map_add':=fun _ _=>by simp;ring
   map_smul':=fun _ _=>by simp;ring }
 map_add' _ _:=LinearMap.ext fun _=>by simp;ring
 map_smul' _ _:=LinearMap.ext fun _=>by simp;ring
private def qu : vb qr where
 form _:=wj
 alt _ v:=by let w:E2:=v;change w 0*w 1-w 1*w 0=0;ring
 nonvanishing _:=⟨(e2 1 0:E2),(e2 0 1:E2),by change (1:ℝ)*1-0*0≠0;norm_num⟩
 smooth:=by
  rintro _ ⟨c,rfl⟩;refine contDiffOn_const (c:=(1:ℝ)).congr fun x _=>?_
  change wj (mfderiv I2 I2 (q4 c).symm x (eSg 0 1)) (mfderiv I2 I2 (q4 c).symm x (eSg 1 1))=1
  rw[zg,zg];simp[wj]
private def qM (a b c : ℝ) : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ where
 toFun u :={
   toFun:=fun v=>a*(u 0*v 0)+b*(u 0*v 1+u 1*v 0)+c*(u 1*v 1)
   map_add':=fun _ _=>by simp;ring
   map_smul':=fun _ _=>by simp;ring }
 map_add' _ _:=LinearMap.ext fun _=>by simp;ring
 map_smul' _ _:=LinearMap.ext fun _=>by simp;ring
private def k8 (E F G : E2 → ℝ) (hE : ContDiff ℝ ∞ E) (M : ContDiff ℝ ∞ F) (P : ContDiff ℝ ∞ G)
 (z : ∀ x a b, E (x + qa a b) = E x)
 (s : ∀ x a b, F (x + qa a b) = F x)
 (r : ∀ x a b, G (x + qa a b) = G x)
 (k : ∀ x, 0 < E x ∧ 0 < E x * G x - F x ^ 2) : qB qr where
 inner q :=
  Quotient.liftOn q (fun x:E2=>qM (E x) (F x) (G x)) fun x y m=>by
   obtain⟨a,b,p⟩:=m;have O:x=y+qa a b:=by rw[add_comm];exact sub_eq_iff_eq_add.mp p
   subst O;rw[z,s,r]
 symm q u v:=by
  obtain⟨x,rfl⟩:=qRp q;let f:E2:=u;let h:E2:=v
  change E x*(f 0*h 0)+F x*(f 0*h 1+f 1*h 0)+G x*(f 1*h 1) =
   E x*(h 0*f 0)+F x*(h 0*f 1+h 1*f 0)+G x*(h 1*f 1)
  ring
 pos q u hu:=by
  obtain⟨x,rfl⟩:=qRp q;let f:E2:=u
  change 0<E x*(f 0*f 0)+F x*(f 0*f 1+f 1*f 0)+G x*(f 1*f 1);obtain⟨h1,h2⟩:=k x
  have n:E x*(E x*(f 0*f 0)+F x*(f 0*f 1+f 1*f 0) +G x*(f 1*f 1)) =
   (E x*f 0+F x*f 1)^2+(E x*G x-F x^2)*f 1^2:=by ring
  have l:0<(E x*f 0+F x*f 1)^2+(E x*G x-F x^2)*f 1^2:=by
   by_cases h1':f 1=0
   · have B:f 0≠0:=fun Q=>hu (qf Q h1')
     have N:0<(E x*f 0)^2:=sq_pos_of_ne_zero (mul_ne_zero h1.ne' B)
     have heq:(E x*f 0+F x*f 1)^2+(E x*G x-F x^2)*f 1^2 =(E x*f 0)^2:=by rw[h1'];ring
     rwa[heq]
   · linarith[sqN (E x*f 0+F x*f 1),mul_pos h2 (sq_pos_of_ne_zero h1')]
  exact pos_of_mul_pos_right (n▸l) h1.le
 smooth:=by
  rintro _ ⟨c,rfl⟩ i j
  have g:∀ x:E2,qM (E x) (F x) (G x) (mfderiv I2 I2 (q4 c).symm x (eSg i 1))
    (mfderiv I2 I2 (q4 c).symm x (eSg j 1)) =
   qM (E x) (F x) (G x) (eSg i 1) (eSg j 1) :=
   fun x=>by rw[zg,zg]
  fin_cases i<;>fin_cases j
  · exact hE.contDiffOn.congr fun x _=>(g x).trans (by simp[qM])
  · exact M.contDiffOn.congr fun x _=>(g x).trans (by simp[qM])
  · exact M.contDiffOn.congr fun x _=>(g x).trans (by simp[qM])
  · exact P.contDiffOn.congr fun x _=>(g x).trans (by simp[qM])
private def xe (g : qB qr) (x : E2) : ℝ := g.inner (qd x) (e2 1 0) (e2 1 0)
private def xF (g : qB qr) (x : E2) : ℝ := g.inner (qd x) (e2 1 0) (e2 0 1)
private def x1 (g : qB qr) (x : E2) : ℝ := g.inner (qd x) (e2 0 1) (e2 0 1)
private lemma v4 (g : qB qr) (x : E2) (b a : TSp I2 (qd x)) (k f h c : ℝ) :
 g.inner (qd x) (k•b+f•a) (h•b+c•a) =k*h*g.inner (qd x) b b+(k*c+f*h)*g.inner (qd x) b a +
   f*c*g.inner (qd x) a a:=by
 simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
  g.symm (qd x) a b];ring
private lemma qD (g : qB qr) (x u v : E2) : g.inner (qd x) u v =
  xe g x*(u 0*v 0)+xF g x*(u 0*v 1+u 1*v 0)+x1 g x*(u 1*v 1):=by
 let f:TSp I2 (qd x):=(e2 1 0:E2);let c:TSp I2 (qd x):=(e2 0 1:E2)
 have hu:(u:TSp I2 (qd x))=u 0•f+u 1•c :=
  qf (by change u 0=u 0*1+u 1*0;ring) (by change u 1=u 0*0+u 1*1;ring)
 have h:(v:TSp I2 (qd x))=v 0•f+v 1•c :=
  qf (by change v 0=v 0*1+v 1*0;ring) (by change v 1=v 0*0+v 1*1;ring)
 refine(cA2 (fun a b=>g.inner (qd x) a b) hu h).trans ((v4 g x f c _ _ _ _).trans ?_)
 change u 0*v 0*xe g x+(u 0*v 1+u 1*v 0)*xF g x+u 1*v 1*x1 g x=_;ring
private lemma xg (g : qB qr) :
 ContDiff ℝ ∞ (xe g)∧ContDiff ℝ ∞ (xF g)∧ContDiff ℝ ∞ (x1 g):=by
 have c:∀ i j:Fin 2,ContDiff ℝ ∞ (fun x:E2 =>
  g.inner (qd x) (eSg i 1) (eSg j 1)):=fun i j =>
  contDiff_iff_contDiffAt.mpr fun x=>by
   have k:ContDiffOn ℝ ∞ (fun y:E2=>g.inner (qd y) (eSg i 1) (eSg j 1)) (ball x (1/4)) :=
    (g.smooth (q4 x) ⟨x,rfl⟩ i j).congr fun y _ =>cA2 (fun a b=>g.inner (qd y) a b)
      (zg x y _).symm (zg x y _).symm
   exact k.contDiffAt (bNh x (by norm_num))
 have h:(eSg (0:Fin 2) (1:ℝ):E2)=e2 1 0:=jD;have f:(eSg (1:Fin 2) (1:ℝ):E2)=e2 0 1:=jW
 refine⟨?_,?_,?_⟩
 · have he:xe g=fun x =>
    g.inner (qd x) (eSg 0 1) (eSg 0 1) :=
    funext fun x=>cA2 (fun a b=>g.inner (qd x) a b) h.symm h.symm
   rw[he];exact c 0 0
 · have he:xF g=fun x =>
    g.inner (qd x) (eSg 0 1) (eSg 1 1) :=
    funext fun x=>cA2 (fun a b=>g.inner (qd x) a b) h.symm f.symm
   rw[he];exact c 0 1
 · have he:x1 g=fun x =>
    g.inner (qd x) (eSg 1 1) (eSg 1 1) :=
    funext fun x=>cA2 (fun a b=>g.inner (qd x) a b) f.symm f.symm
   rw[he];exact c 1 1
private lemma vw (g : qB qr) (x : E2) :
 0<xe g x*x1 g x-xF g x^2 :=
 jP g (qd x) fun a b h=>by
  have he:a•e2 1 0+b•e2 0 1=(0:E2):=h
  exact⟨by
   simpa using(cAg (fun w:E2=>w 0) he),
   by simpa using(cAg (fun w:E2=>w 1) he)⟩
private def qn : qB qr := k8 (fun _=>1) (fun _=>0) (fun _=>1) cd0 cd0 cd0
  (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  (fun _=>⟨by norm_num,by norm_num⟩)
private def qb (τ : K) (hτ : 0 < τ.im) : qB qr :=
 k8 (fun _=>1) (fun _ => τ.re) (fun _ => τ.re^2 + τ.im^2) cd0 cd0 cd0
  (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  (fun _=>⟨by norm_num,by nlinarith[sq_pos_of_pos hτ]⟩)
private lemma vh {X : Type*} [TpS X] [PreconnectedSpace X]
 {f g : X → E2} (hf : Continuous f) (l : Continuous g)
 (heq : ∀ x, qd (f x) = qd (g x)) {x₀ : X} (m : f x₀ = g x₀) : f = g := by
 have a:∀ x,xC (f x-g x):=fun x=>qh.mp (heq x);have b:IsLocallyConstant (fun x=>f x-g x) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x=>by
   filter_upwards[(hf.sub l).continuousAt.preimage_mem_nhds (bNh (f x-g x) z1p)] with y h
   have k:‖(f y-g y)-(f x-g x)‖ < 1:=by simpa[dEq] using h
   exact eq_of_sub_eq_zero (xP (wm (a y) (a x)) k)
 funext x
 have c:=b.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ x₀)
 rw[m,sub_self] at c;exact eq_of_sub_eq_zero c
private def zo (i : Fin 2) : C(qr, vE) where
 toFun:=qLf (s:=k3) (fun x:E2=>xV (x i)) fun x y ⟨a,b,h⟩ =>zb.mpr ⟨if i=0 then a else b,by
   fin_cases i
   · simpa[qa] using cAg (fun v:E2=>v 0) h
   · simpa[qa] using cAg (fun v:E2=>v 1) h⟩
 continuous_toFun:=cql _ (v9.comp (qc (n:=∞) i).continuous)
private lemma jh {x y : E2} (c : zo 0 (qd x) = zo 0 (qd y))
 (h1 : zo 1 (qd x) = zo 1 (qd y)) : qd x = qd y := by
 obtain⟨a,ha⟩:=zb.mp c;obtain⟨b,hb⟩:=zb.mp h1
 exact qh.mpr ⟨a,b,qf (by simpa[qa] using ha) (by simpa[qa] using hb)⟩
private lemma kA {b : Type} [NormedAddCommGroup b] [NormedSpace ℝ b]
 {I : ModelWithCorners ℝ b b} {g : b → E2} (c : Continuous g)
 (hf : ContMDiff I I2 ∞ (qd ∘ g)) : ContMDiff I I2 ∞ g := fun t => by
 let e:=q4 (g t);have a:qd (g t)∈e.source:=by
  change qd (g t)∈qd '' ball (g t) (1/4);exact⟨g t,mBS (by norm_num),rfl⟩
 have f:e∘(qd∘g) =ᶠ[𝓝 t] g:=by
  filter_upwards[c.continuousAt.preimage_mem_nhds (bNh (g t) (by norm_num:(0:ℝ)<1/4))] with s h
  exact z1 (g t) (g s) h
 exact((kG (g t) a).comp t (hf t)).congr_of_eventuallyEq f.symm
private lemma vL {γ : ℝ → qr} (aa : ContMDiff I1 I2 ∞ γ) (h : E2) (r : qd h = γ 0) :
 ∃ l:ℝ→E2,ContDiff ℝ ∞ l∧l 0=h∧∀ t∈Icc (0:ℝ) 1,qd (l t)=γ t:=by
 have h1:∀ i:Fin 2,∃ g:ℝ→ℝ,Continuous g∧g 0=h i ∧∀ t,xV (g t)=zo i (γ t):=fun i=>by
  let g:ℝ→ℝ:=fun t=>h i+zn (fun s=>zo i (γ s)) 0 t;have ae:∀ t,xV (g t)=zo i (γ t):=fun t=>by
   have U:Continuous (fun u:ℝ=>(1-u)*(0:ℝ)+u*t) :=((cc0.sub ci0).mul cc0).add
     (ci0.mul cc0)
   obtain⟨O,_,q,Q⟩:=zw (((zo i).continuous.comp aa.continuous).comp U).continuousOn
   have ah:=q 0 ⟨le_rfl,z01⟩;have ag:=q 1 ⟨z01,le_rfl⟩
   have X:xV (O 0)=zo i (qd h):=by simpa[←r] using ah
   have V:xV (O 1)=zo i (γ t):=by simpa using ag
   have af:zn (fun s=>zo i (γ s)) 0 t=O 1-O 0:=Q
   change xV (h i+zn (fun s=>zo i (γ s)) 0 t)=zo i (γ t)
   have ad:zo i (qd h)=xV (h i):=by fin_cases i<;>rfl
   rw[af];change xV (h i)+(xV (O 1)-xV (O 0))=_;rw[V,X,ad];abel
  refine⟨g,continuous_iff_continuousAt.mpr fun m=>?_,by simp[g,zn,xN],ae⟩
  have hc:Continuous (fun s=>zo i (γ s)):=(zo i).continuous.comp aa.continuous
  obtain⟨p,z⟩:=qRp (zo i (γ m));have ac:zo i (γ m)∈jm p:=z▸x2 p
  obtain⟨δ,hδ,hb⟩:=Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds ((zX p).mem_nhds ac))
  refine(((ca0 (y:=h i+zn (fun s=>zo i (γ s)) 0 m)).add (((xE p).continuousAt ((zX
   p).mem_nhds ac)).comp (f:=fun s=>zo i (γ s)) hc.continuousAt)).sub (ca0 (y:=kJ p
    (zo i (γ m))))).congr
   (evM (bNh m hδ) fun t ht=>?_)
  have aj:=kH (a:=0) (b:=m) (c:=t) hc.continuousOn hc.continuousOn
  have S:∀ s∈uIcc m t,s∈ball m δ:=fun s hs=>mem_ball.mpr (by
   rw[rDE];have ab : |t-m| < δ:=by simpa[rDE] using ht
   rcases mem_uIcc.mp hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    exact abs_lt.mpr ⟨by linarith[(abs_lt.mp ab).1],by linarith[(abs_lt.mp ab).2]⟩)
  have ai:zn (fun s=>zo i (γ s)) m t =
   kJ p (zo i (γ t))-kJ p (zo i (γ m)) :=
   jI ((xE p).comp hc.continuousOn fun s hs=>hb (S s hs)) fun s _=>kI p _
  simp only[g,Pi.add_apply,Pi.sub_apply,comp_apply];linarith
 obtain⟨g0,G,N,E⟩:=h1 0;obtain⟨Y,F,M,B⟩:=h1 1;let l:ℝ→E2:=fun t=>e2 (g0 t) (Y t)
 have k:∀ t,qd (l t)=γ t:=fun t=>by
  obtain⟨y,hy⟩:=qRp (γ t)
  exact(jh (x:=l t) (y:=y) ((E t).trans (cAg (zo 0) hy.symm)) ((B t).trans (cAg (zo 1)
   hy.symm))).trans hy
 have P:Continuous l:=(qC (n:=∞) cd1 cd2).continuous.comp (G.prodMk F)
 exact⟨l,contMDiff_iff_contDiff.mp (kA P (by
  rwa[show qd∘l=γ from
  funext k])),qf (by simp[l,N]) (by simp[l,M]),fun t _=>k t⟩
private lemma kK (g : qB qr) {γ : ℝ → qr} {a : ℝ → E2}
 (f : ContDiff ℝ ∞ a) (b : ∀ t ∈ Icc (0 : ℝ) 1, qd (a t) = γ t) :
 xD g γ=∫ t in 0..1,√(g.inner (qd (a t)) (deriv a t) (deriv a t)):=by
 have h1:∀ t∈Ioo (0:ℝ) 1,√(g.inner (γ t) (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ))) =
  √(g.inner (qd (a t)) (deriv a t) (deriv a t)):=fun t c=>by
  have h:qd∘a =ᶠ[𝓝 t] γ :=evM (Icc_mem_nhds c.1 c.2) fun s l=>b s l
  have r:mfderiv I1 I2 γ t (1:ℝ)=mfderiv I1 I2 (qd∘a) t (1:ℝ) :=dFL h.symm.mfderiv_eq (1:ℝ)
  have n:γ t=qd (a t):=(b t ⟨c.1.le,c.2.le⟩).symm
  have k:(mfderiv I1 I2 γ t (1:ℝ):E2)=deriv a t :=r.trans (xX f t)
  have m:∀{p q:qr} {u:TSp I2 p} {v:TSp I2 q},p=q→(u:E2)=(v:E2)→g.inner p u u=g.inner q v v:=by
   rintro p _ u v rfl rfl;rfl
  exact cAg sqrt (m n k)
 unfold xD curveLength;rw[iLe z01,iLe z01,iIo,iIo];exact sIC mIo h1
private lemma qT (g : qB qr) {σ : ℝ → E2} (a : ContDiff ℝ ∞ σ) : xD g (qd∘σ)=∫ t in 0..1,
  √(g.inner (qd (σ t)) (deriv σ t) (deriv σ t)) :=
 kK g a fun _ _=>rfl
private lemma xr (g : qB qr) {b : ℝ → E2} (a : ContDiff ℝ ∞ b) :
 Continuous (fun t=>√(g.inner (qd (b t)) (deriv b t) (deriv b t))):=by
 refine(qz g (zm.comp a.contMDiff)).congr fun t=>?_
 exact cAg sqrt (cA2 (fun u v=>g.inner (qd (b t)) u v) (xX a t) (xX a t))
private lemma vg {φ : Dif I2 I2 qr qr ∞} {a : E2 → E2}
 (c : ContDiff ℝ ∞ a) (b : ∀ x, qd (a x) = φ (qd x)) (x v : E2) :
 mfderiv I2 I2 φ (qd x) v=fderiv ℝ a x v:=by
 have heq:(qd∘a)=(φ∘qd):=funext b
 have g:=cAg (fun L=>L v) (mfderiv_comp x (zm.mdifferentiable qe (a x))
   ((contMDiff_iff_contDiff.mpr c).mdifferentiable qe x))
 have f:=cAg (fun L=>L v) (mfderiv_comp x (φ.mdifferentiable qe (qd x)) (zm.mdifferentiable qe x))
 have h1:mfderiv I2 I2 (qd∘a) x v=fderiv ℝ a x v :=
  g.trans ((xi (a x) _).trans (by rw[mfderiv_eq_fderiv];rfl))
 have h2:mfderiv I2 I2 (φ∘qd) x v=mfderiv I2 I2 φ (qd x) v :=
  f.trans (cAg (mfderiv I2 I2 φ (qd x)) (xi x v))
 exact h2.symm.trans ((cAg (fun h=>mfderiv I2 I2 h x v) heq.symm).trans h1)
private lemma qt {G : ℝ × ℝ → ℝ} (M : Continuous G) : (∫ y in 0..1,∫ x in 0..1,G (x,y)) =
 ∫ x in 0..1,∫ y in 0..1,G (x,y):=by
 have a:∀{H:ℝ×ℝ→ℝ},Continuous H→(∀ p,0≤H p) →(∫ y in 0..1,∫ x in 0..1,H (x,y)) =
  ∫ x in 0..1,∫ y in 0..1,H (x,y):=fun {H} hHc hH0=>by
  have O:ofReal (∫ y in 0..1,∫ x in 0..1,H (x,y)) =∫⁻ p in Ioc (0:ℝ) 1×ˢIoc (0:ℝ) 1,ofReal (H p):=by
   have r:=setLIntegral_prod_symm (μ:=volume) (ν:=volume)
    (s:=Ioc (0:ℝ) 1) (t:=Ioc (0:ℝ) 1) (f:=fun p=>ofReal (H p))
    (ENNReal.measurable_ofReal.comp hHc.measurable).aemeasurable.restrict
   rw[Measure.volume_eq_prod,r,lintegral_congr_ae (eFA fun y=>by
     have F:Continuous (fun x=>H (x,y)):=hHc.comp (prodMk_left y)
     rw[←oRI F.integrableOn_Ioc (eFA fun x=>hH0 (x,y)),←iLe z01])]
   have q:Continuous (fun y:ℝ=>∫ x in 0..1,H (x,y)) :=cPI (f:=fun y x=>H (x,y)) (hHc.comp csw) 0 1
   rw[←oRI q.integrableOn_Ioc (eFA fun y =>iNn z01 fun x _=>hH0 (x,y)),iLe z01]
  have N:ofReal (∫ x in 0..1,∫ y in 0..1,H (x,y)) =∫⁻ p in Ioc (0:ℝ) 1×ˢIoc (0:ℝ) 1,ofReal (H p):=by
   have E:=setLIntegral_prod (μ:=volume) (ν:=volume)
    (s:=Ioc (0:ℝ) 1) (t:=Ioc (0:ℝ) 1) (f:=fun p=>ofReal (H p))
    (ENNReal.measurable_ofReal.comp hHc.measurable).aemeasurable.restrict
   rw[Measure.volume_eq_prod,E,lintegral_congr_ae (eFA fun x=>by
     have F:Continuous (fun y=>H (x,y)):=hHc.comp (prodMk_right x)
     rw[←oRI F.integrableOn_Ioc (eFA fun y=>hH0 (x,y)),←iLe z01])]
   have q:Continuous (fun x:ℝ=>∫ y in 0..1,H (x,y)) :=cPI (f:=fun x y=>H (x,y)) hHc 0 1
   rw[←oRI q.integrableOn_Ioc (eFA fun x =>iNn z01 fun y _=>hH0 (x,y)),iLe z01]
  have B:0≤∫ y in 0..1,∫ x in 0..1,H (x,y) :=iNn z01 fun y _ =>
    iNn z01 fun x _=>hH0 (x,y)
  have z:0≤∫ x in 0..1,∫ y in 0..1,H (x,y) :=iNn z01 fun x _ =>
    iNn z01 fun y _=>hH0 (x,y)
  rw[←toReal_ofReal B,←toReal_ofReal z,O,N]
 let k:ℝ×ℝ→ℝ:=fun p=>max (G p) 0;let l:ℝ×ℝ→ℝ:=fun p=>max (-G p) 0;have c:Continuous k:=M.max cc0
 have g:Continuous l:=M.neg.max cc0;have b:∀ x y,G (x,y)=k (x,y)-l (x,y):=fun x y=>by
  dsimp[k,l]
  rcases le_or_gt 0 (G (x,y)) with h | h
  · rw[max_eq_left h,max_eq_right (by linarith)];ring
  · rw[max_eq_right h.le,max_eq_left (by linarith)];ring
 simp_rw[b]
 have n:∀ y:ℝ,(∫ x in 0..1,(k (x,y)-l (x,y))) =(∫ x in 0..1,k (x,y))-∫ x in 0..1,l (x,y):=fun y =>
  integral_sub ((c.comp (prodMk_left y)).intervalIntegrable 0 1)
   ((g.comp (prodMk_left y)).intervalIntegrable 0 1)
 have m:∀ x:ℝ,(∫ y in 0..1,(k (x,y)-l (x,y))) =(∫ y in 0..1,k (x,y))-∫ y in 0..1,l (x,y):=fun x =>
  integral_sub ((c.comp (prodMk_right x)).intervalIntegrable 0 1)
   ((g.comp (prodMk_right x)).intervalIntegrable 0 1)
 simp_rw[n,m]
 rw[integral_sub ((cPI (f:=fun x y=>k (x,y)) c 0 1).intervalIntegrable 0 1) ((cPI
   (f:=fun x y=>l (x,y)) g 0 1).intervalIntegrable 0 1),
  integral_sub ((cPI (f:=fun y x=>k (x,y)) (c.comp csw) 0 1).intervalIntegrable 0 1) ((cPI
    (f:=fun y x=>l (x,y)) (g.comp csw) 0 1).intervalIntegrable 0 1),
  a c (fun _=>le_max_right _ _),a g (fun _=>le_max_right _ _)]
private lemma xY {F : ℝ × ℝ → ℝ} (c : Continuous F) (y a b : ℝ) :
 IntervalIntegrable (fun x=>F (x,y)) volume a b :=
 (c.comp (prodMk_left y)).intervalIntegrable a b
private lemma yq {F : ℝ × ℝ → ℝ} (c : Continuous F) (x a b : ℝ) :
 IntervalIntegrable (fun y=>F (x,y)) volume a b :=
 (c.comp (prodMk_right x)).intervalIntegrable a b
private lemma jj {f : E2 → qr} (hf : ContMDiff I2 I2 ∞ f) :
 ∃ B:E2 → E2,ContDiff ℝ ∞ B∧∀ x,qd (B x)=f x:=by
 have h1:∀ i:Fin 2,∃ g:E2→ℝ,Continuous g∧∀ x,xV (g x)=zo i (f x):=fun i=>by
  let b:E2→vE:=fun x=>zo i (f x);have c:Continuous b:=(zo i).continuous.comp hf.continuous
  obtain⟨s₀,N⟩:=qRp (b 0);let g:E2→ℝ:=fun x=>s₀+qx (fun t=>b (t•x))
  have O:∀ x,xV (g x)=b x:=fun x=>by
   obtain⟨Q,E,F,k⟩:=wg (c.comp (ci0.smul cc0)).continuousOn (s₀:=s₀)
     (show xV s₀=b ((0:ℝ)•x) by rwa[zero_smul])
   have P:qx (fun t=>b (t•x))=Q 1-Q 0:=zZ E k;rw[show g x=Q 1 from by dsimp only[g];rw[P,F];ring]
   simpa using k 1 ⟨z01,le_rfl⟩
  refine⟨g,continuous_iff_continuousAt.mpr fun a=>?_,O⟩
  obtain⟨h,l⟩:=qRp (b a);have M:b a∈jm h:=l▸x2 h
  obtain⟨X,hδ,hb⟩:=Metric.mem_nhds_iff.mp (c.continuousAt.preimage_mem_nhds ((zX h).mem_nhds M))
  refine(((ca0 (y:=s₀+qx (fun t=>b (t•a)))).add (((xE h).continuousAt ((zX
   h).mem_nhds M)).comp (f:=b) c.continuousAt)).sub (ca0 (y:=kJ h (b a)))).congr
   (evM (bNh a hδ) fun x Y=>?_)
  have hH:=xT (H:=fun p:ℝ×ℝ=>b (p.2•((1-p.1)•a+p.1•x)))
   (c.comp (cf2.smul (((cc0.sub cf1).smul
    cc0).add (cf1.smul cc0)))).continuousOn
  simp only[sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add,xN] at hH
  have U:qx (fun s=>b ((1-s)•a+s•x))=kJ h (b x)-kJ h (b a):=by
   have hc:ContinuousOn (fun s:ℝ=>kJ h (b ((1-s)•a+s•x))) (Icc 0 1) :=
    (xE h).comp (c.comp (((cc0.sub ci0).smul
     cc0).add (ci0.smul cc0))).continuousOn fun s V =>
     hb ((convex_ball a X) (mBS hδ) Y (sub_nonneg.mpr V.2) V.1 (by ring))
   simpa using zZ hc fun s _=>kI h _
  simp only[g,Pi.add_apply,Pi.sub_apply,comp_apply];linarith
 obtain⟨g0,z,q⟩:=h1 0;obtain⟨G,r,m⟩:=h1 1;let B:E2→E2:=fun x=>e2 (g0 x) (G x)
 have heq:∀ x,qd (B x)=f x:=fun x=>by
  obtain⟨y,S⟩:=qRp (f x)
  exact(jh (x:=B x) (y:=y) ((q x).trans (cAg (zo 0) S.symm)) ((m x).trans (cAg (zo 1)
   S.symm))).trans S
 exact⟨B,contMDiff_iff_contDiff.mp (kA ((qC (n:=∞) cd1 cd2).continuous.comp (z.prodMk r))
  (by rwa[show qd∘B=f from funext heq])),heq⟩
private lemma kV {F : E2 → E2} {p q r s : ℤ} (z : ∀ x, F (x + e2 1 0) = F x + qa p q)
 (l : ∀ x, F (x + e2 0 1) = F x + qa r s)
 (x : E2) (a b : ℤ) :
 F (x+qa a b)=F x+qa (p*a+r*b) (q*a+s*b):=by
 have c:∀ N G M E:ℤ,qa N G+qa M E=qa (N+M) (G+E) :=fun N G M E=>qf (by simp[qa]) (by simp[qa])
 have h1:∀(m:ℤ) y,F (y+qa m 0)=F y+qa (p*m) (q*m):=fun m=>by
  induction m using induction_on with
  | zero=>exact fun y=>by simp[qa,show e2 0 0=0 from qf rfl rfl]
  | succ k g =>
    intro y
    rw[show y+qa ((k:ℤ)+1) 0=(y+qa k 0)+e2 1 0 from
     qf (by simp[qa,add_assoc]) (by simp[qa]),z,g,add_assoc,c,
     mul_add,mul_one,mul_add,mul_one]
  | pred k g =>
    intro y;have h:=z (y+qa (-(k:ℤ)-1) 0)
    rw[show y+qa (-(k:ℤ)-1) 0+e2 1 0=y+qa (-(k:ℤ)) 0 from
     qf (by simp[qa];ring) (by simp[qa]),g] at h
    refine eq_of_sub_eq_zero (qf ?_ ?_)
    · have B:=cAg (fun w:E2=>w 0) h;simp[qa] at B ⊢;linarith
    · have f:=cAg (fun w:E2=>w 1) h;simp[qa] at f ⊢;linarith
 have h2:∀(n:ℤ) y,F (y+qa 0 n)=F y+qa (r*n) (s*n):=fun n=>by
  induction n using induction_on with
  | zero=>exact fun y=>by simp[qa,show e2 0 0=0 from qf rfl rfl]
  | succ k g =>
    intro y
    rw[show y+qa 0 ((k:ℤ)+1)=(y+qa 0 k)+e2 0 1 from
     qf (by simp[qa]) (by simp[qa,add_assoc]),l,g,add_assoc,c,
     mul_add,mul_one,mul_add,mul_one]
  | pred k g =>
    intro y;have h:=l (y+qa 0 (-(k:ℤ)-1))
    rw[show y+qa 0 (-(k:ℤ)-1)+e2 0 1=y+qa 0 (-(k:ℤ)) from
     qf (by simp[qa]) (by simp[qa];ring),g] at h
    refine eq_of_sub_eq_zero (qf ?_ ?_)
    · have B:=cAg (fun w:E2=>w 0) h;simp[qa] at B ⊢;linarith
    · have f:=cAg (fun w:E2=>w 1) h;simp[qa] at f ⊢;linarith
 rw[show x+qa a b=(x+qa a 0)+qa 0 b from qf (by simp[qa]) (by simp[qa]),h2,h1,add_assoc,c]
private lemma wl {g : E2 → ℝ} (N : ContDiff ℝ ∞ g) (x y : ℝ) :
 fderiv ℝ (fun z=>fderiv ℝ g z (e2 0 1)) (e2 x y) (e2 1 0) =
  fderiv ℝ (fun z=>fderiv ℝ g z (e2 1 0)) (e2 x y) (e2 0 1):=by
 let k:E2→(E2→ℝ)→E2→ℝ:=fun v h z=>fderiv ℝ h z v
 have m:∀ v {h},ContDiff ℝ ∞ h→ContDiff ℝ ∞ (k v h):=fun v {_} p =>
  (cAp ℝ ℝ v).contDiff.comp (p.fderiv_right (by norm_num))
 have E:Continuous (fun w:ℝ×ℝ=>e2 w.1 w.2) :=(qC (n:=∞) cd1 cd2).continuous
 have V:∀{h},ContDiff ℝ ∞ h→∀ a b c r,
  HasDerivAt (fun t=>h (e2 (c+r*t) b)) (r*k (e2 1 0) h (e2 (c+r*a) b)) a :=
  fun {h} p a b c r=>by
   simpa only[comp_def,id_eq,k,mul_comm
    r,mul_one,one_mul,coe_comp,smulRight_apply,id_apply,one_smul] using
    ((p.differentiable qe _).hasFDerivAt.comp (c+r*a) (vA _ b)).hasDerivAt.comp a
     (((dId a).const_mul r).const_add c)
 have U:∀{h},ContDiff ℝ ∞ h→∀ a b c r,
  HasDerivAt (fun s=>h (e2 a (c+r*s))) (r*k (e2 0 1) h (e2 a (c+r*b))) b :=
  fun {h} p a b c r=>by
   simpa only[comp_def,id_eq,k,mul_comm
    r,mul_one,one_mul,coe_comp,smulRight_apply,id_apply,one_smul] using
    ((p.differentiable qe _).hasFDerivAt.comp (c+r*b) (z7 a _)).hasDerivAt.comp b
     (((dId b).const_mul r).const_add c)
 have M:∀{h},ContDiff ℝ ∞ h→∀ a b r,(∫ s in 0..1,∫ t in 0..1,
   r*(r*k (e2 1 0) (k (e2 0 1) h) (e2 (a+r*t) (b+r*s)))) =
  h (e2 (a+r) (b+r))-h (e2 (a+r) b)-(h (e2 a (b+r))-h (e2 a b)) :=
  fun {h} p a b r=>by
   have hc:Continuous (fun w:ℝ×ℝ =>
    r*k (e2 1 0) (k (e2 0 1) h) (e2 (a+r*w.1) (b+r*w.2))) :=
    cc0.mul ((m _ (m _ p)).continuous.comp (E.comp ((cc0.add (cc0.mul cf1)).prodMk
     (cc0.add (cc0.mul cf2)))))
   have B:∀ s,(∫ t in 0..1,r*(r*k (e2 1 0) (k (e2 0 1) h) (e2 (a+r*t) (b+r*s)))) =
    r*k (e2 0 1) h (e2 (a+r) (b+r*s))-r*k (e2 0 1) h (e2 a (b+r*s)) :=
    fun s=>by
     rw[iCl,←mul_sub];congr 1;simpa only[mul_one,mul_zero,add_zero] using iFt
      (fun t _=>V (m _ p) t (b+r*s) a r) (xY hc s 0 1)
   have P:∀ u,IntervalIntegrable (fun s=>r*k (e2 0 1) h (e2 u (b+r*s))) volume 0 1 :=
    fun u=>(cc0.mul ((m _ p).continuous.comp
     (E.comp (cc0.prodMk (cc0.add (cc0.mul ci0)))))).intervalIntegrable 0 1
   simp_rw[B];rw[integral_sub (P (a+r)) (P a)]
   congr 1<;>simpa only[mul_one,mul_zero,add_zero] using iFt (fun s _=>U p _ s b r) (P _)
 let q:E2→E2:=fun z=>e2 (z 1) (z 0);have O:ContDiff ℝ ∞ q:=qC (qc 1) (qc 0)
 have G:∀{h},ContDiff ℝ ∞ h→∀ a b,k (e2 0 1) (h∘q) (e2 b a)=k (e2 1 0) h (e2 a b) ∧
  k (e2 1 0) (h∘q) (e2 b a)=k (e2 0 1) h (e2 a b):=fun p a b =>
  ⟨by
   simpa using(U (p.comp O) b a 0 1).unique (by simpa[comp_def,q] using V p a b 0 1),
   by simpa using(V (p.comp O) b a 0 1).unique (by simpa[comp_def,q] using U p a b 0 1)⟩
 have Y:∀ a b,k (e2 1 0) (k (e2 0 1) (g∘q)) (e2 b a) =
  k (e2 0 1) (k (e2 1 0) g) (e2 a b):=fun a b=>by
  have he:k (e2 0 1) (g∘q)=k (e2 1 0) g∘q:=funext fun z=>by
   have hz:e2 (z 0) (z 1)=z:=qf rfl rfl;simpa only[comp_apply,q,hz] using(G N (z 1) (z 0)).1
  rw[he];exact(G (m _ N) a b).2
 let D:ℝ×ℝ→ℝ:=fun w=>k (e2 1 0) (k (e2 0 1) g) (e2 w.1 w.2) - k (e2 0 1) (k (e2 1 0) g) (e2 w.1 w.2)
 have ae:Continuous D:=((m _ (m _ N)).continuous.sub (m _ (m _ N)).continuous).comp E;by_contra aa
 obtain⟨r,ag,ah⟩:=continuousAt_iff.mp ae.continuousAt
  (|D (x,y)| / 2) (half_pos (abs_pos.mpr (sub_ne_zero.mpr aa)))
 set l:=r/2;have hε:0<l:=half_pos ag
 have ab:∀{h},ContDiff ℝ ∞ h→Continuous (fun w:ℝ×ℝ =>
  l*(l*h (e2 (x+l*w.1) (y+l*w.2)))):=fun p =>
  cc0.mul (cc0.mul (p.continuous.comp (E.comp ((cc0.add (cc0.mul cf1)).prodMk
   (cc0.add (cc0.mul cf2))))))
 have af:=ab (m (e2 1 0) (m (e2 0 1) N));have X:=ab (m (e2 0 1) (m (e2 1 0) N))
 have hB:=M (N.comp O) y x l;simp_rw[Y] at hB;rw[←qt X] at hB
 have h0:(∫ s in 0..1,∫ t in 0..1,l*(l*D (x+l*t,y+l*s)))=0:=by
  simp_rw[D,mul_sub,fun s=>integral_sub (xY af s 0 1) (xY X s 0 1)]
  rw[integral_sub ((cPI (f:=fun s t=>l*(l*k (e2 1 0) (k (e2 0 1) g) (e2 (x+l*t) (y+l*s))))
    (af.comp csw) 0 1).intervalIntegrable 0 1)
   ((cPI (f:=fun s t=>l*(l*k (e2 0 1) (k (e2 1 0) g) (e2 (x+l*t) (y+l*s))))
    (X.comp csw) 0 1).intervalIntegrable 0 1),M N x y l,hB]
  simp only[comp_apply,q,cons_val_zero,cons_val_one];ring
 let sg:ℝ:=if 0<D (x,y) then 1 else -1
 have Q:∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,0<sg*(l*(l*D (x+l*t,y+l*s))) :=
  fun s hs t B=>by
   have ac:=abs_lt.mp (by
    simpa only[rDE] using ah (show dist (x+l*t,y+l*s) (x,y)<r from max_lt
     (by rw[rDE,add_sub_cancel_left,abs_of_nonneg (mlN hε.le B.1)];dsimp only[l];nlinarith[B.2,ag])
     (by
      rw[rDE,add_sub_cancel_left,abs_of_nonneg (mlN hε.le hs.1)];dsimp only[l];nlinarith[hs.2,ag])))
   have:0<sg*D (x+l*t,y+l*s):=by
    dsimp only[sg];split_ifs with h
    · rw[abs_of_pos h] at ac;linarith
    · rw[abs_of_neg (lLN (le_of_not_gt h) (sub_ne_zero.mpr aa))] at ac;linarith
   nlinarith[mul_pos hε hε]
 let F:ℝ×ℝ→ℝ:=fun w=>sg*(l*(l*D (x+l*w.1,y+l*w.2)));have ad:Continuous F :=
  cc0.mul (cc0.mul (cc0.mul (ae.comp ((cc0.add (cc0.mul cf1)).prodMk (cc0.add (cc0.mul cf2))))))
 have S:=integral_pos z1p (cPI (f:=fun s t=>F (t,s)) (ad.comp csw) 0 1).continuousOn
  (fun s hs=>iNn z01 fun t B=>(Q s ⟨hs.1.le,hs.2⟩ t B).le)
  ⟨0,⟨le_rfl,z01⟩,integral_pos z1p (ad.comp (prodMk_left 0)).continuousOn
   (fun t B=>(Q 0 ⟨le_rfl,z01⟩ t ⟨B.1.le,B.2⟩).le)
   ⟨0,⟨le_rfl,z01⟩,Q 0 ⟨le_rfl,z01⟩ 0 ⟨le_rfl,z01⟩⟩⟩
 dsimp only[F] at S;simp_rw[iCl (μ:=volume) sg] at S;rw[h0,mul_zero] at S;linarith
private lemma xy (φ : Dif I2 I2 qr qr ∞) : ∃(m E:E2 → E2) (p q r s:ℤ),
  ContDiff ℝ ∞ m∧ContDiff ℝ ∞ E ∧
  (∀ x,qd (m x)=φ (qd x))∧(∀ y,qd (E y)=φ.symm (qd y)) ∧
  (∀ x,E (m x)=x)∧(∀ y,m (E y)=y) ∧
  (∀ x,m (x+e2 1 0)=m x+qa p q) ∧
  (∀ x,m (x+e2 0 1)=m x+qa r s) ∧
  (p*s-q*r=1∨p*s-q*r = -1) ∧
  (∀ x,E (x+e2 1 0)=E x+(p*s-q*r)•qa s (-q)) ∧
  (∀ x,E (x+e2 0 1)=E x+(p*s-q*r)•qa (-r) p) ∧
  (zO qu φ→p*s-q*r=1) ∧
  (x0 φ→p=1∧q=0∧r=0∧s=1):=by
 obtain⟨m,O,ao⟩:=jj (φ.contMDiff.comp zm);obtain⟨aq,a8,af⟩:=jj (φ.symm.contMDiff.comp zm)
 have c:∀ x,qd (m x)=φ (qd x):=ao;have aa:∀ y,qd (aq y)=φ.symm (qd y):=af
 obtain⟨a0,b0,ap⟩:xC (aq (m 0)):=by
  have h0:qd (aq (m 0))=qd 0 :=(aa (m 0)).trans (by rw[c 0,φ.symm_apply_apply]);simpa using qh.mp h0
 let E:E2→E2:=fun y=>aq y-qa a0 b0;have ak:ContDiff ℝ ∞ E:=a8.sub cd0
 have M:∀ y,qd (E y)=φ.symm (qd y):=fun y =>
  (qh.mpr ⟨-a0,-b0,qf (by simp[E,qa]) (by simp[E,qa])⟩).trans (aa y)
 have ag:∀ x,E (m x)=x:=cFn (vh (ak.comp O).continuous ci0
   (fun x=>by simp[M,c]) (x₀:=0) (by simp[E,ap]))
 have N:∀ y,m (E y)=y:=cFn (vh (O.comp ak).continuous ci0
   (fun y=>by simp[c,M]) (x₀:=m 0) (by simp[ag 0]))
 have ab:∀(F:E2→E2),Continuous F →(∀ x v,xC v→xC (F (x+v)-F x)) →
  ∀ v,xC v→∃ a b:ℤ,∀ x,F (x+v)=F x+qa a b :=
  fun F aG aF v hv=>by
   obtain⟨a,b,a4⟩:=aF 0 v hv
   exact⟨a,b,cFn (vh (aG.comp (ci0.add cc0)) (aG.add cc0) (fun y=>qh.mpr (by
     convert wm (aF y v hv) ⟨a,b,rfl⟩ using 1;abel))
    (x₀:=0) (eq_add_of_sub_eq' a4))⟩
 have ax:∀ x v,xC v→xC (m (x+v)-m x):=fun x _ ⟨a,b,hv⟩ =>qh.mp (by rw[hv,c,c,q5])
 have aw:∀ x v,xC v→xC (E (x+v)-E x):=fun x _ ⟨a,b,hv⟩ =>qh.mp (by rw[hv,M,M,q5])
 have a3:xC (e2 1 0):=⟨1,0,by simp[qa]⟩;have a2:xC (e2 0 1):=⟨0,1,by simp[qa]⟩
 obtain⟨p,q,au⟩:=ab m O.continuous ax (e2 1 0) a3;obtain⟨r,s,ar⟩:=ab m O.continuous ax (e2 0 1) a2
 obtain⟨p',q',az⟩:=ab E ak.continuous aw (e2 1 0) a3
 obtain⟨r',s',ay⟩:=ab E ak.continuous aw (e2 0 1) a2;have X:=kV au ar
 have S:p*p'+r*q'=1∧q*p'+s*q'=0:=by
  have h:=N (0+e2 1 0);rw[az,X,N 0] at h
  exact⟨by exact_mod_cast (by
   simpa[qa] using cAg (fun w:E2=>w 0) h :
   ((p*p'+r*q':ℤ):ℝ)=1),
   by exact_mod_cast (by
    simpa[qa] using cAg (fun w:E2=>w 1) h :
    ((q*p'+s*q':ℤ):ℝ)=0)⟩
 have Q:p*r'+r*s'=0∧q*r'+s*s'=1:=by
  have h:=N (0+e2 0 1);rw[ay,X,N 0] at h
  exact⟨by exact_mod_cast (by
   simpa[qa] using cAg (fun w:E2=>w 0) h :
   ((p*r'+r*s':ℤ):ℝ)=0),
   by exact_mod_cast (by
    simpa[qa] using cAg (fun w:E2=>w 1) h :
    ((q*r'+s*s':ℤ):ℝ)=1)⟩
 let d:ℤ:=p*s-q*r;have ad:d*(p'*s'-q'*r')=1:=by
  calc (p*s-q*r)*(p'*s'-q'*r')
  =(p*p'+r*q')*(q*r'+s*s')-(p*r'+r*s')*(q*p'+s*q'):=by ring
   _=1:=by rw[S.1,S.2,Q.1,Q.2];ring
 have G:d=1∨d=-1:=Int.eq_one_or_neg_one_of_mul_eq_one ad
 have av:d*d=1:=by rcases G with h | h<;>simp[h]
 have aL:p'=d*s:=by
  have h:d*p'=s:=by dsimp[d];linear_combination s*S.1-r*S.2
  linear_combination d*h-p'*av
 have aK:q'=d*(-q):=by
  have h:d*q'=-q:=by dsimp[d];linear_combination -q*S.1+p*S.2
  linear_combination d*h-q'*av
 have aJ:r'=d*(-r):=by
  have h:d*r'=-r:=by dsimp[d];linear_combination s*Q.1-r*Q.2
  linear_combination d*h-r'*av
 have aI:s'=d*p:=by
  have h:d*s'=p:=by dsimp[d];linear_combination -q*Q.1+p*Q.2
  linear_combination d*h-s'*av
 have a7:∀ x,E (x+e2 1 0)=E x+d•qa s (-q):=fun x=>by
  rw[az,aL,aK];exact cAg (E x + ·) (qf (by simp[qa,zsmul_eq_mul]) (by simp[qa,zsmul_eq_mul]))
 have a6:∀ x,E (x+e2 0 1)=E x+d•qa (-r) p:=fun x=>by
  rw[ay,aJ,aI];exact cAg (E x + ·) (qf (by simp[qa,zsmul_eq_mul]) (by simp[qa,zsmul_eq_mul]))
 have aM:zO qu φ→d=1:=fun ho=>by
  let f:E2→ℝ:=fun z=>m z 0;let g:E2→ℝ:=fun z=>m z 1;have hf:ContDiff ℝ ∞ f:=(qc 0).comp O
  have hg:ContDiff ℝ ∞ g:=(qc 1).comp O;let P:ℝ×ℝ→E2:=fun w=>e2 w.1 w.2
  have ac:ContDiff ℝ ∞ P:=qC cd1 cd2;let V:(E2→ℝ)→E2→ℝ:=fun h z=>fderiv ℝ h z (e2 1 0)
  let U:(E2→ℝ)→E2→ℝ:=fun h z=>fderiv ℝ h z (e2 0 1)
  have l:∀{h},ContDiff ℝ ∞ h→ContDiff ℝ ∞ (V h):=fun {h} hh =>
   (cAp ℝ ℝ (e2 1 0)).contDiff.comp (hh.fderiv_right (by norm_num))
  have k:∀{h},ContDiff ℝ ∞ h→ContDiff ℝ ∞ (U h):=fun {h} hh =>
   (cAp ℝ ℝ (e2 0 1)).contDiff.comp (hh.fderiv_right (by norm_num))
  have am:∀{h},ContDiff ℝ ∞ h→∀ x y,HasDerivAt (fun u=>h (e2 u y)) (V h (e2 x y)) x :=
   fun {h} hh x y=>by
    have h1:=((hh.differentiable qe (e2 x y)).hasFDerivAt.comp x (vA x y)).hasDerivAt
    simpa[comp_def,V,U] using h1
  have al:∀{h},ContDiff ℝ ∞ h→∀ x y,HasDerivAt (fun v=>h (e2 x v)) (U h (e2 x y)) y :=
   fun {h} hh x y=>by
    have h1:=((hh.differentiable qe (e2 x y)).hasFDerivAt.comp y (z7 x y)).hasDerivAt
    simpa[comp_def,V,U] using h1
  have a1:∀ x y,V (U g) (e2 x y)=U (V g) (e2 x y):=wl hg
  have ah:∀ z,0<V f z*U g z-U f z*V g z:=fun z=>by
   have hp:=ho (qd z) (e2 1 0) (e2 0 1) (by change (0:ℝ)<1*1-0*0;norm_num)
   have aO:=vg O c z (e2 1 0);have aN:=vg O c z (e2 0 1)
   change 0<(WithLp.ofLp (mfderiv I2 I2 φ (qd z) (e2 1 0))) 0 *
    (WithLp.ofLp (mfderiv I2 I2 φ (qd z) (e2 0 1))) 1 -
    (WithLp.ofLp (mfderiv I2 I2 φ (qd z) (e2 1 0))) 1 *
     (WithLp.ofLp (mfderiv I2 I2 φ (qd z) (e2 0 1))) 0 at hp
   rw[aO,aN] at hp;have hc:∀(i:Fin 2) (v:E2),(fderiv ℝ m z v) i=fderiv ℝ (fun w=>m w i) z v :=
    fun i v=>(((proj i:E2 →L[ℝ] ℝ).hasFDerivAt.comp z
     ((O.differentiable qe z).hasFDerivAt)).fderiv▸rfl)
   simp only[hc] at hp;dsimp only[f,g,V,U];linarith
  have aj:∀ x y,f (e2 (x+1) y)=f (e2 x y)+p∧g (e2 (x+1) y)=g (e2 x y)+q :=
   fun x y=>by
    have h:=au (e2 x y);rw[show e2 x y+e2 1 0=e2 (x+1) y from qf (by simp) (by simp)] at h
    exact⟨by
     simpa[f,qa] using cAg (fun w:E2=>w 0) h,
     by simpa[g,qa] using cAg (fun w:E2=>w 1) h⟩
  have ai:∀ x y,f (e2 x (y+1))=f (e2 x y)+r∧g (e2 x (y+1))=g (e2 x y)+s :=
   fun x y=>by
    have h:=ar (e2 x y);rw[show e2 x y+e2 0 1=e2 x (y+1) from qf (by simp) (by simp)] at h
    exact⟨by
     simpa[f,qa] using cAg (fun w:E2=>w 0) h,
     by simpa[g,qa] using cAg (fun w:E2=>w 1) h⟩
  have aB:∀ y,U g (e2 1 y)=U g (e2 0 y):=fun y =>
   ((al hg 1 y).congr_of_eventuallyEq (evM univ_mem fun v _=>by
    simpa only[zero_add] using((aj 0 v).2).symm)).deriv.symm.trans ((al hg 0 y).add_const
     (q:ℝ)).deriv
  have aC:∀ x,V g (e2 x 1)=V g (e2 x 0):=fun x =>
   ((am hg x 1).congr_of_eventuallyEq (evM univ_mem fun u _=>by
    simpa only[zero_add] using((ai u 0).2).symm)).deriv.symm.trans ((am hg x 0).add_const
     (s:ℝ)).deriv
  let A:ℝ×ℝ→ℝ:=fun w=>V f (P w)*U g (P w)+f (P w)*V (U g) (P w)
  let B:ℝ×ℝ→ℝ:=fun w=>U f (P w)*V g (P w)+f (P w)*U (V g) (P w)
  have an:Continuous A:=(((l hf).continuous.mul (k hg).continuous).add
   (hf.continuous.mul (l (k hg)).continuous)).comp ac.continuous
  have ae:Continuous B:=(((k hf).continuous.mul (l hg).continuous).add
   (hf.continuous.mul (k (l hg)).continuous)).comp ac.continuous
  have aQ:(∫ y in 0..1,∫ x in 0..1,A (x,y))=(p:ℝ)*s:=by
   have hr:∀ y,(∫ x in 0..1,A (x,y))=(p:ℝ)*U g (e2 0 y):=fun y=>by
    rw[iFt
     (f:=fun x=>f (e2 x y)*U g (e2 x y)) (fun x _=>(am hf x y).mul (am (k hg) x y)) (xY an y 0 1),
     aB y,show f (e2 1 y)=f (e2 0 y)+p by have:=(aj 0 y).1;rwa[zero_add] at this];ring
   simp_rw[hr];rw[iCl,iFt (fun y _=>al hg 0 y) (((k hg).continuous.comp (ac.continuous.comp
      (prodMk_right 0))).intervalIntegrable 0 1),
    show g (e2 0 1)=g (e2 0 0)+s by have:=(ai 0 0).2;rwa[zero_add] at this];ring
  have aP:(∫ y in 0..1,∫ x in 0..1,B (x,y))=(r:ℝ)*q:=by
   rw[qt ae];have hr:∀ x,(∫ y in 0..1,B (x,y))=(r:ℝ)*V g (e2 x 0):=fun x=>by
    rw[iFt
     (f:=fun y=>f (e2 x y)*V g (e2 x y)) (fun y _=>(al hf x y).mul (al (l hg) x y)) ((ae.comp
      (prodMk_right x)).intervalIntegrable 0 1),
     aC x,show f (e2 x 1)=f (e2 x 0)+r by have:=(ai x 0).1;rwa[zero_add] at this];ring
   simp_rw[hr];rw[iCl,iFt (fun x _=>am hg x 0) (((l hg).continuous.comp (ac.continuous.comp
      (prodMk_left 0))).intervalIntegrable 0 1),
    show g (e2 1 0)=g (e2 0 0)+q by have:=(aj 0 0).2;rwa[zero_add] at this];ring
  have a9:(∫ y in 0..1,∫ x in 0..1,(A (x,y)-B (x,y)))=(d:ℝ):=by
   simp_rw[fun y=>integral_sub (xY an y 0 1) (xY ae y 0 1)]
   rw[integral_sub ((cPI (f:=fun y x=>A (x,y)) (an.comp csw) 0 1).intervalIntegrable 0 1)
    ((cPI (f:=fun y x=>B (x,y)) (ae.comp csw) 0 1).intervalIntegrable 0 1),aQ,aP]
   dsimp only[d];push_cast;ring
  have aD:0<(d:ℝ):=by
   rw[←a9];have a5:∀ x y,A (x,y)-B (x,y)=V f (e2 x y)*U g (e2 x y) -
    U f (e2 x y)*V g (e2 x y):=fun x y=>by dsimp only[A,B,P];rw[a1];ring
   exact integral_pos z1p (cPI
     (f:=fun y x=>A (x,y)-B (x,y)) ((an.sub ae).comp csw) 0 1).continuousOn
    (fun y _=>iNn z01 fun x _ =>(a5 x y).symm▸(ah _).le)
    ⟨0,⟨le_rfl,z01⟩,integral_pos z1p ((an.sub ae).comp (prodMk_left 0)).continuousOn
     (fun x _=>(a5 x 0).symm▸(ah _).le)
     ⟨0,⟨le_rfl,z01⟩,(a5 0 0).symm▸ah _⟩⟩
  rcases G with h | h
  · exact h
  · exfalso;rw[h] at aD;norm_num at aD
 have aA:x0 φ→p=1∧q=0∧r=0∧s=1:=by
  rintro⟨H,hH,aS,aR⟩
  have Y:∀ v:E2,xC v→m (0+v)-m 0=v:=fun v ⟨a,b,a4⟩=>by
   have hv:qd v=qd 0:=qh.mpr ⟨a,b,by simpa using a4⟩
   have hi:∀ i:Fin 2,(m (0+v)-m 0) i=v i:=fun i=>by
    have aE:ContinuousOn (fun p:ℝ×ℝ=>zo i (H p.1 (qd (p.2•v)))) (Icc 0 1×ˢIcc 0 1) :=
     ((zo i).continuous.comp (hH.continuous.comp (cf1.prodMk
      (continuous_quot_mk.comp (cf2.smul cc0))))).continuousOn
    have aU:=xT (H:=fun p:ℝ×ℝ=>zo i (H p.1 (qd (p.2•v)))) aE
    have aH:qx (fun s=>zo i (H s (qd ((1:ℝ)•v)))) =qx (fun s=>zo i (H s (qd ((0:ℝ)•v)))) :=
     vl (aE.comp (ci0.prodMk cc0).continuousOn fun s hs=>⟨hs,z01,le_rfl⟩) fun s
      _=>by simp only[one_smul,zero_smul];rw[hv]
    have aT:qx (fun t=>zo i (H 1 (qd (t•v)))) =qx (fun t=>zo i (H 0 (qd (t•v)))):=by linarith
    have h0:qx (fun t=>zo i (H 0 (qd (t•v))))=v i:=by
     have:=zZ (α:=fun t=>zo i (H 0 (qd (t•v)))) (Γ:=fun t=>(t•v) i) (((qc (n:=∞) i).continuous.comp
       (ci0.smul cc0)).continuousOn)
      (fun t _=>by dsimp only;rw[aS];rfl)
     simpa[zero_smul,one_smul] using this
    have h1:qx (fun t=>zo i (H 1 (qd (t•v))))=(m (0+v)-m 0) i:=by
     have:=zZ (α:=fun t=>zo i (H 1 (qd (t•v)))) (Γ:=fun t=>m (t•v) i)
      (((qc (n:=∞) i).continuous.comp (O.continuous.comp (ci0.smul cc0))).continuousOn)
      (fun t _=>by dsimp only;rw[aR,←c];rfl)
     simpa[zero_smul,one_smul,zero_add] using this
    exact(h1.symm.trans aT).trans h0
   exact qf (hi 0) (hi 1)
  have h1:=Y (e2 1 0) a3;rw[au 0,add_sub_cancel_left] at h1
  have h2:=Y (e2 0 1) a2;rw[ar 0,add_sub_cancel_left] at h2
  exact⟨by exact_mod_cast (by
   simpa[qa] using cAg (fun w:E2=>w 0) h1 :
   (p:ℝ)=1),
   by exact_mod_cast (by
    simpa[qa] using cAg (fun w:E2=>w 1) h1 :
    (q:ℝ)=0),
   by exact_mod_cast (by
    simpa[qa] using cAg (fun w:E2=>w 0) h2 :
    (r:ℝ)=0),
   by exact_mod_cast (by
    simpa[qa] using cAg (fun w:E2=>w 1) h2 :
    (s:ℝ)=1)⟩
 exact⟨m,E,p,q,r,s,O,ak,c,M,ag,N,au,ar,G,a7,a6,aM,aA⟩
private def q2 (g : qB qr) (u : E2 → ℝ) (x : E2) : ℝ := (x1 g x*(fderiv ℝ u x (e2 1 0))^2 -
  2*xF g x*fderiv ℝ u x (e2 1 0)*fderiv ℝ u x (e2 0 1) +
  xe g x*(fderiv ℝ u x (e2 0 1))^2) /
  √(xe g x*x1 g x-xF g x^2)
private lemma vQ (g : qB qr) (u : E2 → ℝ) (x : E2) : 0 ≤ q2 g u x := by
 dsimp only[q2];set a:=fderiv ℝ u x (e2 1 0);set c:=fderiv ℝ u x (e2 0 1)
 have hE:0<xe g x:=g.pos (qd x) (e2 1 0) fun h =>(one_ne_zero (α:=ℝ))
   (by simpa using(cAg (fun w:E2=>w 0) (show(e2 1 0:E2)=0 from h)))
 refine dvN (nonneg_of_mul_nonneg_right ?_ hE) (srN _)
 have b:xe g x*(x1 g x*a^2-2*xF g x*a*c+xe g x*c^2) =
  (xe g x*c-xF g x*a)^2+(xe g x*x1 g x-xF g x^2)*a^2:=by
  ring
 rw[b];exact add_nonneg (sqN _) (mlN (vw g x).le (sqN _))
private def qW (g : qB qr) (u : E2 → ℝ) : ℝ := ∫ y in 0..1,∫ x in 0..1,q2 g u (e2 x y)
private lemma zq (g : qB qr) {u : E2 → ℝ} (hu : ContDiff ℝ ∞ u) :
 Continuous (q2 g u):=by
 obtain⟨hE,h,f⟩:=xg g
 have c:Continuous (fderiv ℝ u) :=(hu.of_le (by simp):ContDiff ℝ 1 u).continuous_fderiv one_ne_zero
 have b:Continuous (fun x=>fderiv ℝ u x (e2 1 0)) :=(cAp ℝ ℝ (e2 1 0)).continuous.comp c
 have a:Continuous (fun x=>fderiv ℝ u x (e2 0 1)) :=(cAp ℝ ℝ (e2 0 1)).continuous.comp c
 exact((((f.continuous.mul (b.pow 2)).sub (((cc0.mul h.continuous).mul b).mul a)).add
  (hE.continuous.mul (a.pow 2)))).div
  (Continuous.sqrt ((hE.continuous.mul f.continuous).sub (h.continuous.pow 2)))
  fun x=>(sqrt_pos.mpr (vw g x)).ne'
private lemma jX (g : qB qr) {u : E2 → ℝ} (hu : ContDiff ℝ ∞ u)
 {a b : ℤ} {c : ℝ} (f : ∀ x, u (x + qa a b) = u x + c) (x : E2) :
 q2 g u (x+qa a b)=q2 g u x:=by
 have h1:fderiv ℝ (fun y=>u (y+qa a b)) x=fderiv ℝ u (x+qa a b):=by
  have hd:=(hu.differentiable qe (x+qa a b)).hasFDerivAt.comp x
   ((hasFDerivAt_id x).add_const (qa a b))
  exact hd.fderiv.trans (by ext w;simp)
 have h2:fderiv ℝ (fun y=>u (y+qa a b)) x=fderiv ℝ u x:=by simp_rw[f];exact fderiv_add_const c
 dsimp only[q2,xe,xF,x1];rw[q5,h1.symm.trans h2]
private lemma xG {F G : ℝ × ℝ → ℝ} (b : Continuous F) (a : Continuous G)
 (h : ∀ x y : ℝ, F (x, y) ≤ G (x, y)) :
 (∫ y in 0..1,∫ x in 0..1,F (x,y)) ≤∫ y in 0..1,∫ x in 0..1,G (x,y) :=
 iMo z01 ((cPI (f:=fun y x=>F (x,y)) (b.comp csw) 0 1).intervalIntegrable 0 1)
  ((cPI (f:=fun y x=>G (x,y)) (a.comp csw) 0 1).intervalIntegrable 0 1)
  fun y _=>iMo z01 ((b.comp (prodMk_left y)).intervalIntegrable 0 1)
   ((a.comp (prodMk_left y)).intervalIntegrable 0 1) fun x _=>h x y
private lemma k6 {F G : ℝ × ℝ → ℝ} (g : Continuous F) (c : Continuous G) (a b : ℝ) :
 (∫ y in 0..1,∫ x in 0..1,(a*F (x,y)+b*G (x,y))) =a*(∫ y in 0..1,∫ x in 0..1,F (x,y)) +
  b*∫ y in 0..1,∫ x in 0..1,G (x,y):=by
 have h:∀ y:ℝ,(∫ x in 0..1,(a*F (x,y)+b*G (x,y))) =
  a*(∫ x in 0..1,F (x,y))+b*∫ x in 0..1,G (x,y):=fun y=>by
  rw[integral_add ((xY g y 0 1).const_mul a) ((xY c y 0 1).const_mul b),iCl,iCl]
 simp_rw[h]
 rw[integral_add (((cPI (f:=fun y x=>F (x,y)) (g.comp csw) 0 1).intervalIntegrable 0 1).const_mul a)
  (((cPI (f:=fun y x=>G (x,y)) (c.comp csw) 0 1).intervalIntegrable 0 1).const_mul b),
  iCl,iCl]
private lemma wF (L : E2 →L[ℝ] E2) :
 L.det=(L (e2 1 0)) 0*(L (e2 0 1)) 1-(L (e2 1 0)) 1*(L (e2 0 1)) 0:=by
 change L.toLinearMap.det=_
 rw[←det_toMatrix (basisFun (Fin 2) ℝ).toBasis,det_fin_two]
 simp[toMatrix_apply,EuclideanSpace.basisFun_apply,jD,jW,mul_comm]
private lemma vM {a c : E2 → E2} (g : ContDiff ℝ ∞ a) (f : ContDiff ℝ ∞ c)
 (b : ∀ x, c (a x) = x) (x : E2) :
 (fderiv ℝ c (a x)).comp (fderiv ℝ a x)=cId ℝ E2 ∧
 (fderiv ℝ a x).det≠0:=by
 have k:(fderiv ℝ c (a x)).comp (fderiv ℝ a x)=cId ℝ E2:=by
  have h:=((f.differentiable qe (a x)).hasFDerivAt.comp x
   (g.differentiable qe x).hasFDerivAt).fderiv
  rwa[show c∘a=id from funext b,fderiv_id,eq_comm] at h
 refine⟨k,fun m=>(one_ne_zero (α:=ℝ)) ?_⟩
 have l:=LinearMap.det_comp (fderiv ℝ c (a x)).toLinearMap (fderiv ℝ a x).toLinearMap
 rwa[show(fderiv ℝ c (a x)).toLinearMap.comp (fderiv ℝ a x).toLinearMap=LinearMap.id from
  LinearMap.ext fun z=>dFL k z,LinearMap.det_id,
  show(fderiv ℝ a x).toLinearMap.det=0 from m,mul_zero] at l
private lemma vT {φ : Dif I2 I2 qr qr ∞} {E Ψ : E2 → E2} (aa : ContDiff ℝ ∞ E) (a2 : ContDiff ℝ ∞ Ψ)
 (O : ∀ x, qd (E x) = φ (qd x)) (af : ∀ y, qd (Ψ y) = φ.symm (qd y))
 (ae : ∀ x, Ψ (E x) = x) (ag : ∀ y, E (Ψ y) = y)
 {H : E2 → ℝ} (az : Continuous H) (ac : ∀ x, 0 ≤ H x)
 (a4 : ∀ y a b, H (y + qa a b) = H y) :
 (∫ y in 0..1,∫ x in 0..1,H (e2 x y)) =
  ∫ y in 0..1,∫ x in 0..1,H (E (e2 x y))*|(fderiv ℝ E (e2 x y)).det|:=by
 let g:(Fin 2→ℝ) ≃L[ℝ] E2:=(EuclideanSpace.equiv (Fin 2) ℝ).symm
 let k:(Fin 2→ℝ)→Fin 2→ℝ:=fun v=>g.symm (E (g v));let l:(Fin 2→ℝ)→Fin 2→ℝ:=fun v=>g.symm (Ψ (g v))
 have ap:ContDiff ℝ ∞ k:=g.symm.contDiff.comp (aa.comp g.contDiff)
 have ao:ContDiff ℝ ∞ l:=g.symm.contDiff.comp (a2.comp g.contDiff)
 have P:LeftInverse l k:=fun v=>by simp[k,l,ae]
 have aq:∀ v,(fderiv ℝ k v).det=(fderiv ℝ E (g v)).det:=fun v=>by
  have hd:fderiv ℝ k v=(g.symm.toContinuousLinearMap.comp (fderiv ℝ E (g v))).comp
   g.toContinuousLinearMap:=(g.symm.hasFDerivAt.comp v
   ((aa.differentiable qe (g v)).hasFDerivAt.comp v g.hasFDerivAt)).fderiv
  change (fderiv ℝ k v).toLinearMap.det=(fderiv ℝ E (g v)).toLinearMap.det
  rw[hd];exact LinearMap.det_conj (fderiv ℝ E (g v)).toLinearMap g.symm.toLinearEquiv
 let F:Set (Fin 2→ℝ):={v | v 0∈Ico (0:ℝ) 1∧v 1∈Ico (0:ℝ) 1}
 have N:mSp F:=(measurableSet_Ico.preimage (continuous_apply 0).measurable).inter
  (measurableSet_Ico.preimage (continuous_apply 1).measurable)
 have a1:mSp (k '' F):=(show k '' F=l ⁻¹' F from ext fun y =>
  ⟨fun⟨x,hx,he⟩=>he▸by simpa[P x] using hx,
   fun hy=>⟨l y,hy,by simp[k,l,ag]⟩⟩)▸N.preimage ao.continuous.measurable
 let Y:ℤ→ℤ→Fin 2→ℝ:=fun a b=>![(a:ℝ),(b:ℝ)];have U:∀ a b,g (Y a b)=qa a b:=fun _ _=>qf rfl rfl
 have ab:∀{m:ℤ} {r s:ℝ},r∈Ico (0:ℝ) 1→s∈Ico (0:ℝ) 1→(m:ℝ)=r-s→m=0 :=
  fun {m _ _} h1 h2 he=>by
   have:(-1:ℤ)<m:=by exact_mod_cast (show(-1:ℝ)<m by linarith[h1.1,h2.2])
   have:m<1:=by exact_mod_cast (show(m:ℝ)<1 by linarith[h1.2,h2.1])
   omega
 have ax:∀ v:Fin 2→ℝ,v-Y ⌊v 0⌋ ⌊v 1⌋∈F:=fun v =>
  ⟨⟨sub_nonneg.mpr (floor_le _),sub_lt_iff_lt_add'.mpr (lt_floor_add_one _)⟩,
   ⟨sub_nonneg.mpr (floor_le _),sub_lt_iff_lt_add'.mpr (lt_floor_add_one _)⟩⟩
 have ah:(∫⁻ y in k '' F,ofReal (H (g y))) =∫⁻ y in F,ofReal (H (g y)):=by
  let A:ℤ×ℤ→Set (Fin 2→ℝ):=fun p=>F ∩ (· + Y p.1 p.2) ⁻¹' (k '' F)
  let B:ℤ×ℤ→Set (Fin 2→ℝ):=fun p=>(k '' F) ∩ (· - Y p.1 p.2) ⁻¹' F
  have an:∀ p,mSp (A p):=fun _ =>N.inter (a1.preimage (ci0.add cc0).measurable)
  have a6:∀ p,mSp (B p):=fun _ =>a1.inter (N.preimage (ci0.sub cc0).measurable)
  have av:Pairwise (onFun Disjoint A):=fun p q ak =>
   disjoint_left.mpr fun y hp hq=>ak (by
    obtain⟨S,X,aj⟩:=hp.2;obtain⟨Q,aw,ai⟩:=hq.2
    have h1:E (g S)=g y+qa p.1 p.2:=by simpa[k,U] using cAg g aj
    have h2:E (g Q)=g y+qa q.1 q.2:=by simpa[k,U] using cAg g ai
    obtain⟨a,b,al⟩:xC (g S-g Q):=qh.mp (φ.injective ((O _).symm.trans
     ((by rw[h1,h2,q5,q5]:qd (E (g S))=qd (E (g Q))).trans (O _))))
    have ha:=ab X.1 aw.1 (by simpa[qa,g] using(cAg (· 0) al).symm)
    have hb:=ab X.2 aw.2 (by simpa[qa,g] using(cAg (· 1) al).symm)
    have hx:S=Q:=g.injective (sub_eq_zero.mp (by rw[al,ha,hb];exact qf (by simp[qa]) (by simp[qa])))
    have he:=add_left_cancel ((hx▸h1).symm.trans h2)
    exact pEx (by exact_mod_cast (by simpa[qa] using cAg (· 0) he:(p.1:ℝ)=q.1))
     (by exact_mod_cast (by simpa[qa] using cAg (· 1) he:(p.2:ℝ)=q.2)))
  have au:Pairwise (onFun Disjoint B):=fun p q ak =>disjoint_left.mpr fun z hp hq=>ak (pEx
    (sub_eq_zero.mp (ab hp.2.1 hq.2.1 (by dsimp[Y];push_cast;ring))).symm
    (sub_eq_zero.mp (ab hp.2.2 hq.2.2 (by dsimp[Y];push_cast;ring))).symm)
  have a7 : ⋃ p,A p=F:=ext fun y=>⟨fun h=>(mem_iUnion.mp h).choose_spec.1,fun hy =>
   mem_iUnion.mpr (by
    let M:=l y-Y ⌊l y 0⌋ ⌊l y 1⌋
    obtain⟨c,d,a3⟩:=qh.mp (show qd (E (g M))=qd (g y) by
     rw[O,show qd (g M)=qd (Ψ (g y)) from qh.mpr ⟨-⌊l y 0⌋,-⌊l y 1⌋,
      qf (by simp[M,l,U,qa]) (by simp[M,l,U,qa])⟩,
      af,φ.apply_symm_apply])
    exact⟨(c,d),hy,M,ax _,g.injective (by
     simp only[k,g.apply_symm_apply,map_add,U];exact eq_add_of_sub_eq' a3)⟩)⟩
  have a5 : ⋃ p,B p=k '' F:=ext fun z =>
   ⟨fun h=>(mem_iUnion.mp h).choose_spec.1,fun hz=>mem_iUnion.mpr ⟨(⌊z 0⌋,⌊z 1⌋),hz,ax z⟩⟩
  rw[←a5,←a7,lintegral_iUnion a6 au,lintegral_iUnion an av];refine tsum_congr fun p=>?_
  rw[show B p=(· + Y p.1 p.2) '' A p from ext fun z =>
   ⟨fun⟨h1,h2⟩=>⟨z-Y p.1 p.2,⟨h2,by simpa using h1⟩,sub_add_cancel _ _⟩,
    fun⟨y,⟨h1,h2⟩,he⟩=>he▸⟨h2,by simpa using h1⟩⟩,
   lIm volume (an p) (f:=fun y=>y+Y p.1 p.2)
    (fun y _=>((hasFDerivAt_id y).add_const (Y p.1 p.2)).hasFDerivWithinAt)
    (fun _ _ _ _=>add_right_cancel) _]
  exact setLIntegral_congr_fun (an p) fun y _=>by
   simp[show(cId ℝ (Fin 2→ℝ)).det=1 from LinearMap.det_id,U,a4 (g y)]
 have ad:=lIm volume N
  (fun x _=>(ap.differentiable qe x).hasFDerivAt.hasFDerivWithinAt) P.injective.injOn
  (fun y=>ofReal (H (g y)))
 have ay:∀ G:E2→ℝ,Continuous G→(∀ x,0≤G x) →(∫⁻ x in F,ofReal (G (g x))) =
   ofReal (∫ y in 0..1,∫ x in 0..1,G (e2 x y)):=fun G am a0=>by
  let V:(ℝ×ℝ) ≃ᵐ (Fin 2→ℝ):=(MeasurableEquiv.finTwoArrow:(Fin 2→ℝ) ≃ᵐ _).symm
  rw[←(volume_preserving_finTwoArrow ℝ).symm.setLIntegral_comp_preimage_emb
   V.measurableEmbedding,show V ⁻¹' F=Ico (0:ℝ) 1×ˢIco (0:ℝ) 1 by ext ⟨a,b⟩;simp[V,F]]
  exact(setLIntegral_prod_symm (μ:=volume) (ν:=volume) (s:=Ico (0:ℝ) 1) (t:=Ico (0:ℝ) 1)
   (f:=fun p:ℝ×ℝ=>ofReal (G (g (V p))))
   (ENNReal.measurable_ofReal.comp ((am.comp g.continuous).measurable.comp
    V.measurable)).aemeasurable.restrict).trans (by
  simp_rw[show ∀ w:ℝ×ℝ,g (V w)=e2 w.1 w.2 from fun⟨_,_⟩=>qf rfl rfl]
  rw[lintegral_congr_ae (eFA fun b=>by
   rw[rCS Ico_ae_eq_Ioc,←oRI (f:=fun a=>G (e2 a b))
    (am.comp (qC (n:=∞) cdi cd0).continuous).integrableOn_Ioc
    (eFA fun a=>a0 _),←iLe z01]),
   rCS Ico_ae_eq_Ioc,←oRI (cPI (f:=fun y x=>G (e2 x y))
     (am.comp (qC (n:=∞) cd2 cd1).continuous) 0 1).integrableOn_Ioc
    (eFA fun _=>iNn z01 fun _ _=>a0 _),
   ←iLe z01])
 let G2:E2→ℝ:=fun x=>H (E x)*|(fderiv ℝ E x).det|
 have ar:Continuous G2:=(az.comp aa.continuous).mul (continuous_det.comp
  ((aa.of_le (by simp):ContDiff ℝ 1 E).continuous_fderiv one_ne_zero)).abs
 rw[ah,show(∫⁻ x in F,ofReal |(fderiv ℝ k x).det| *
  ofReal (H (g (k x))))=∫⁻ x in F,ofReal (G2 (g x)) from
  setLIntegral_congr_fun N fun x _=>by simp[G2,k,aq,←ENNReal.ofReal_mul (aNn _),mul_comm],
  ay H az ac,ay G2 ar fun _=>mlN (ac _) (aNn _)] at ad
 exact(ENNReal.ofReal_eq_ofReal_iff (iNn z01 fun _ _ =>iNn z01 fun _ _=>ac _)
  (iNn z01 fun _ _ =>iNn z01 fun _ _=>mlN (ac _) (aNn _))).mp ad
private lemma xS {r f : qB qr} {φ : Dif I2 I2 qr qr ∞} {K_ : ℝ} (aD : kN r f φ K_) {B M : E2 → E2}
 (af : ContDiff ℝ ∞ B) (X : ContDiff ℝ ∞ M)
 (aa : ∀ x, qd (B x) = φ (qd x)) (Y : ∀ y, qd (M y) = φ.symm (qd y))
 (V : ∀ x, M (B x) = x) (ag : ∀ y, B (M y) = y)
 {u : E2 → ℝ} (hu : ContDiff ℝ ∞ u)
 (a0 : ∀ a b : ℤ, ∃ c : ℝ, ∀ x, u (x + qa a b) = u x + c) :
 qW f (u∘M)≤K_*qW r u:=by
 have a8:=vg af aa;have aE:∀ x,q2 f (u∘M) (B x)*|(fderiv ℝ B x).det|≤K_*q2 r u x:=fun x=>by
  let S:=fderiv ℝ u x;let L:=fderiv ℝ B x;obtain⟨a4,U⟩:=vM af X V x
  have ab:∀ w,fderiv ℝ (u∘M) (B x) (L w)=S w:=fun w=>by
   rw[fderiv_comp (B x) (hu.differentiable qe _) (X.differentiable qe _),
    cCA,
    show fderiv ℝ M (B x) (L w)=(fderiv ℝ M (B x)).comp L w from rfl,a4]
   simp[S,V x]
  let E1:=xe r x;let F1:=xF r x;let G1:=x1 r x;have aj:=vw r x;let k:=√(E1*G1-F1^2)
  have E:0<k:=sqrt_pos.mpr aj;have aq:k^2=E1*G1-F1^2:=sq_sqrt aj.le
  have aA:0<E1:=r.pos (qd x) (e2 1 0) fun h =>
   (one_ne_zero (α:=ℝ)) (by simpa using cAg (fun w:E2=>w 0) (show(e2 1 0:E2)=0 from h))
  let F:=√E1;have ac:0<F:=sqrt_pos.mpr aA;have am:F^2=E1:=sq_sqrt aA.le
  let P:E2:=e2 F⁻¹ 0;let O:E2:=e2 (-F1/(F*k)) (F/k);have aw:r.inner (qd x) P P=1:=by
   rw[qD];change E1*(F⁻¹*F⁻¹)+F1*(F⁻¹*0+0*F⁻¹)+G1*(0*0)=1;field_simp[ac.ne'];linarith
  have av:r.inner (qd x) O O=1:=by
   rw[qD]
   change E1*((-F1/(F*k))*(-F1/(F*k))) +F1*((-F1/(F*k))*(F/k)+(F/k)*(-F1/(F*k))) +G1*((F/k)*(F/k))=1
   have az:F^4=E1^2:=by rw[show F^4=(F^2)^2 by ring,am]
   field_simp[ac.ne',E.ne'];rw[az,aq,am];ring
  have an:r.inner (qd x) P O=0:=by
   rw[qD];change E1*(F⁻¹*(-F1/(F*k)))+F1*(F⁻¹*(F/k)+0*(-F1/(F*k)))+G1*(0*(F/k))=0
   field_simp[ac.ne',E.ne'];simp only[mul_zero,add_zero,neg_zero]
   rw[show F*F=E1 by rw[←sq];exact am];ring
  have Q:∀ v:E2,v=v 0•e2 1 0+v 1•e2 0 1:=fun v=>qf (by simp) (by simp)
  have ak:q2 r u x=k*(S P^2+S O^2):=by
   have h1:S P=F⁻¹*S (e2 1 0):=by conv_lhs=>rw[Q P];simp[P]
   have h2:S O=(-F1/(F*k))*S (e2 1 0)+(F/k)*S (e2 0 1):=by
    conv_lhs=>rw[Q O];simp[O]
   rw[h1,h2];dsimp only[q2];change (G1*_-2*F1*_*_+E1*_)/k=_;field_simp[ac.ne',E.ne'];rw[am,aq];ring
  let N:=√(S P^2+S O^2);have a9:N^2=S P^2+S O^2:=sq_sqrt (by positivity)
  by_cases hN:N=0
  · have h0:S P^2+S O^2=0:=by rw[←a9,hN,zero_pow two_ne_zero]
    have a1:∀ w,S w=0:=fun w=>by
     rw[show w=(F*w 0+F1/F*w 1)•P+(k/F*w 1)•O from qf (by dsimp[P,O];field_simp[ac.ne',E.ne'];ring)
       (by dsimp[P,O];field_simp[ac.ne',E.ne'];ring),
      map_add,map_smul,map_smul,show S P=0 by nlinarith,show S O=0 by nlinarith];simp
    have a2:fderiv ℝ (u∘M) (B x)=0:=ContinuousLinearMap.ext fun y=>by
     obtain⟨ao,_⟩:=vM X af ag (B x);have hy:=(dFL ao y).symm
     simp only[cCA,id_apply,V x] at hy;rw[hy,ab,a1];simp
    rw[show q2 f (u∘M) (B x)=0 by simp[q2,a2],ak,h0];simp
  · have ay:0<N:=lLN (srN _) (nSy hN);let c:=S P/N;let s:=S O/N
    have aI:c^2+s^2=1:=by dsimp[c,s];field_simp[ay.ne'];linarith
    let b1:=c•P+s•O;let b2:=(-s)•P+c•O
    have al:=aD.2 (qd x) b2 b1 ((v4 r x P O _ _ _ _).trans (by rw[aw,av,an];linarith))
     ((v4 r x P O _ _ _ _).trans (by rw[aw,av,an];linarith))
     ((v4 r x P O _ _ _ _).trans (by rw[aw,av,an];ring))
    have au:∀ ae ad,f.inner (φ (qd x)) (mfderiv I2 I2 φ (qd x) ae)
     (mfderiv I2 I2 φ (qd x) ad)=f.inner (qd (B x)) (L ae) (L ad):=fun ae ad =>
     (cA2 (fun a b=>f.inner (φ (qd x)) a b) (a8 x ae) (a8 x ad)).trans ((fun {p q:qr} (h:p=q) (a
      b:E2)=>by subst h;rfl:∀{p q:qr},p=q→∀ a b:E2,f.inner p a b=f.inner q a b) ((aa x).symm) _ _)
    rw[au b1 b1,au b2 b2,au b2 b1] at al;let l:=L b1;let g:=L b2;let dL:=L.det
    have ax:l 0*g 1-l 1*g 0=dL*k⁻¹:=by
     have aH:b1 0*b2 1-b1 1*b2 0=k⁻¹:=by
      dsimp[b1,b2,P,O]
      have:(c^2+s^2)*(F⁻¹*(F/k))=k⁻¹:=by rw[aI,one_mul];field_simp[ac.ne',E.ne']
      linarith
     have h1:l=b1 0•L (e2 1 0)+b1 1•L (e2 0 1):=by
      change L b1=_;conv_lhs=>rw[Q b1];rw[map_add,map_smul,map_smul]
     have h2:g=b2 0•L (e2 1 0)+b2 1•L (e2 0 1):=by
      change L b2=_;conv_lhs=>rw[Q b2];rw[map_add,map_smul,map_smul]
     rw[h1,h2];simp only[PiLp.add_apply,pMA,smul_eq_mul];dsimp only[dL];rw[←aH,wF];ring
    have ai:=vw f (B x);let G:=√(xe f (B x)*x1 f (B x)-xF f (B x)^2);have ah:0<G:=sqrt_pos.mpr ai
    have hJ:√(f.inner (qd (B x)) g g*f.inner (qd (B x)) l l -
     f.inner (qd (B x)) g l^2)=G*|dL| * k⁻¹:=by
     rw[qD,qD,qD,show (xe f (B x)*(g 0*g 0)+xF f (B x)*(g 0*g 1+g 1*g 0)+x1 f (B x)*(g 1*g 1)) *
      (xe f (B x)*(l 0*l 0)+xF f (B x)*(l 0*l 1+l 1*l 0)+x1 f (B x)*(l 1*l 1)) -
      (xe f (B x)*(g 0*l 0)+xF f (B x)*(g 0*l 1+g 1*l 0)+x1 f (B x)*(g 1*l 1))^2 =
      (G*|dL| * k⁻¹)^2 by
       calc _=(xe f (B x)*x1 f (B x)-xF f (B x)^2)*(l 0*g 1-l 1*g 0)^2:=by ring
        _=_:=by rw[←sq_sqrt ai.le,ax,mul_pow,mul_pow,←sq_abs dL];ring,
      sqrt_sq (by positivity)]
    let dU:=fderiv ℝ (u∘M) (B x);have a6:l 0*dU (e2 1 0)+l 1*dU (e2 0 1)=N:=by
     have hc:dU l=N:=(ab b1).trans (by
      simp only[b1,map_add,map_smul,smul_eq_mul,c,s];field_simp[ay.ne'];linarith)
     conv_lhs at hc=>rw[Q l]
     simpa using hc
    have a5:g 0*dU (e2 1 0)+g 1*dU (e2 0 1)=0:=by
     have hc:dU g=0:=(ab b2).trans (by
      simp only[b2,map_add,map_smul,smul_eq_mul,c,s];field_simp[ay.ne'];ring)
     conv_lhs at hc=>rw[Q g]
     simpa using hc
    have a7:dL*k⁻¹≠0:=mul_ne_zero U (inv_ne_zero E.ne')
    have aC:dU (e2 1 0)=g 1*N/(dL*k⁻¹):=by rw[eq_div_iff a7,←ax];linear_combination g 1*a6-l 1*a5
    have aB:dU (e2 0 1)=-g 0*N/(dL*k⁻¹):=by
     rw[eq_div_iff a7,←ax];linear_combination -g 0*a6+l 0*a5
    have ar:q2 f (u∘M) (B x) =f.inner (qd (B x)) g g*N^2/(G*(dL*k⁻¹)^2):=by
     dsimp only[q2];change _/G=_;rw[aC,aB,qD];field_simp[ah.ne',U,E.ne'];ring
    rw[hJ] at al;rw[ar,ak,←a9];have aG:0 < |dL|:=abs_pos.mpr U
    rw[show f.inner (qd (B x)) g g*N^2/(G*(dL*k⁻¹)^2)*|L.det| =
     f.inner (qd (B x)) g g/(G*|dL| * k⁻¹)*(k*N^2) by
      change _*|dL|=_;rw[mul_pow,←sq_abs dL];field_simp[ah.ne',aG.ne',E.ne']]
    exact mlR ((div_le_iff₀ (by positivity)).mpr al) (by positivity)
 have aJ:∀ y a b,q2 f (u∘M) (y+qa a b)=q2 f (u∘M) y:=fun y a b=>by
  have hl:∀ w,xC (M (w+qa a b)-M w):=fun w =>qh.mp (by rw[Y,Y,q5])
  obtain⟨m,n,aF⟩:=hl 0;obtain⟨c,hc⟩:=a0 m n
  have a3:=cFn (vh (X.continuous.comp (ci0.add (cc0 (y:=qa a b))))
   (X.continuous.add (cc0 (y:=qa m n)))
   (fun w=>qh.mpr (by
    change xC (M (w+qa a b)-(M w+qa m n))
    rw[show M (w+qa a b)-(M w+qa m n)=M (w+qa a b)-M w-qa m n by abel]
    exact wm (hl w) ⟨m,n,rfl⟩))
   (x₀:=0) (by simpa using eq_add_of_sub_eq' aF))
  exact jX f (hu.comp X) (fun z=>by
   have h3:M (z+qa a b)=M z+qa m n:=a3 z;change u _=u (M z)+c;rw[h3,hc]) y
 have ap:=(qC (n:=∞) cd1 cd2).continuous;unfold qW
 rw[vT af X aa Y V ag (zq f (hu.comp X)) (vQ f _) aJ]
 exact(xG (((zq f (hu.comp X)).comp (af.continuous.comp ap)).mul
  (continuous_det.comp
   (((af.of_le (by simp):ContDiff ℝ 1 B).continuous_fderiv one_ne_zero).comp ap)).abs)
  (cc0.mul ((zq r hu).comp ap)) fun x y=>aE (e2 x y)).trans_eq
  (by simp)
private def qH (m : ℕ) (x : E2) : ℝ := 1+(m:ℝ)^3*cos (π*x 0)^(2*m^3) * (1-cos ((m:ℝ)*π*x 1)^(2*m^8))
private lemma x7 (m : ℕ) : ContDiff ℝ ∞ (qH m) := by
 have a:ContDiff ℝ ∞ (fun x:E2=>cos (π*x 0)) :=contDiff_cos.comp (cd0.mul (qc 0))
 have h1:ContDiff ℝ ∞ (fun x:E2=>cos ((m:ℝ)*π*x 1)) :=contDiff_cos.comp (cd0.mul (qc 1))
 exact cd0.add ((cd0.mul (a.pow _)).mul (cd0.sub (h1.pow _)))
private lemma zN (a : ℝ) (k : ℤ) (N : ℕ) :
 cos (a+k*π)^(2*N)=cos a^(2*N):=by
 have b:cos (a+k*π)^2=cos a^2:=by
  rw[Real.cos_add_int_mul_pi,mul_pow]
  have h1:((-1:ℝ)^k)^2=1:=by rw[←zpow_natCast,←zpow_mul,mul_comm k (2:ℕ),zpow_mul];norm_num
  rw[h1,one_mul]
 rw[pow_mul,pow_mul,b]
private lemma jr (m : ℕ) (x : E2) (a b : ℤ) :
 qH m (x+qa a b)=qH m x:=by
 unfold qH;have c:(x+qa a b) 0=x 0+a:=by simp[qa]
 have h1:(x+qa a b) 1=x 1+b:=by simp[qa]
 rw[c,h1,show π*(x 0+a)=π*x 0+a*π by ring,
  zN,
  show(m:ℝ)*π*(x 1+b) =(m:ℝ)*π*x 1+((m:ℤ)*b:ℤ)*π by push_cast;ring,
  zN]
private lemma z4 (m : ℕ) (x : E2) : 1 ≤ qH m x := by
 unfold qH;have b:0≤cos (π*x 0)^(2*m^3):=by rw[pow_mul];positivity
 have a:cos ((m:ℝ)*π*x 1)^(2*m^8)≤1:=by rw[pow_mul];exact pow_le_one₀ (sqN _) (cos_sq_le_one _)
 linarith[mlN (mlN (by positivity:(0:ℝ)≤(m:ℝ)^3) b) (sub_nonneg.mpr a)]
private lemma wk {m : ℕ} (f : m ≠ 0) (a : ℝ) (k : ℤ) :
 qH m (e2 a ((k:ℝ)/m))=1:=by
 unfold qH;have c:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr f;have h1:(e2 a ((k:ℝ)/m)) 1=(k:ℝ)/m:=rfl
 have b:(m:ℝ)*π*((k:ℝ)/m)=0+k*π:=by field_simp[c];ring
 rw[h1,b,zN,cos_zero,one_pow,sub_self,mul_zero,add_zero]
private lemma jO (t : ℝ) : |sin t| ≤ |t| := by
 have c:sin t=∫ s in (0:ℝ)..t,cos s:=by
  rw[iFt (fun s _=>hasDerivAt_sin s) (continuous_cos.intervalIntegrable 0 t),sin_zero,sub_zero]
 rw[c,←norm_eq_abs];have h:=norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=1)
  fun s _=>by rw[norm_eq_abs];exact abs_cos_le_one s
 simpa using h
private lemma qL {f : ℝ → ℝ} (b : Continuous f) (g : Periodic f 1)
 (a : ℝ) : (∫ x in a..(a + 1), f x) = ∫ x in 0..1, f x := by
 have c:(∫ x in (0:ℝ)..a,f (x+1))=∫ x in (0:ℝ)..a,f x :=iCg fun x _=>g x
 rw[integral_comp_add_right,zero_add] at c
 have h1:(∫ x in (0:ℝ)..a,f x)+(∫ x in a..(a+1),f x)=∫ x in (0:ℝ)..(a+1),f x :=iAj
   (b.intervalIntegrable 0 a) (b.intervalIntegrable a (a+1))
 have h2:(∫ x in 0..1,f x)+(∫ x in (1:ℝ)..(a+1),f x) =∫ x in (0:ℝ)..(a+1),f x :=iAj
   (b.intervalIntegrable 0 1) (b.intervalIntegrable 1 (a+1))
 linarith
private lemma kO {u : ℝ} (l : 0 ≤ u) (k : u ≤ 1 / 2) :
 2*u≤sin (π*u):=by
 let g:ℝ→ℝ:=fun t=>sin (π*t)-2*t;let f:ℝ→ℝ:=fun t=>π*cos (π*t)-2
 have x:∀ t:ℝ,HasDerivAt g (f t) t:=fun t=>by
  have Q:HasDerivAt (fun s=>sin (π*s)) (π*cos (π*t)) t:=by
   simpa[comp_def,mul_one,mul_comm] using
    (hasDerivAt_sin (π*t)).comp t ((dId t).const_mul π)
  have q:HasDerivAt (fun s=>2*s) 2 t:=by simpa using(dId t).const_mul (2:ℝ)
  exact Q.sub q
 have c:AntitoneOn f (Icc 0 (1/2)):=fun a ha b hb E =>sub_le_sub_right (mlL
   (Real.cos_le_cos_of_nonneg_of_le_pi (mlN pi_pos.le ha.1) (by nlinarith[pi_pos,hb.2])
    (mlL E pi_pos.le)) pi_pos.le) 2
 have B:g 0=0:=by simp[g]
 have z:g (1/2)=0:=by dsimp[g];rw[show π*(1/2)=π/2 by ring,sin_pi_div_two];ring
 have m:Continuous f :=(cc0.mul (continuous_cos.comp (cc0.mul ci0))).sub
   cc0
 by_contra P
 have y:g u<0:=by dsimp[g];linarith
 have p:0<u:=lLN l fun h=>by subst h;linarith
 have M:u<1/2:=lLN k fun h=>by subst h;linarith
 have G:(∫ t in (0:ℝ)..u,f t)=g u:=by rw[iFt (fun t _=>x t) (m.intervalIntegrable 0 u),B,sub_zero]
 have F:(∫ t in u..(1/2),f t)=-g u:=by
  rw[iFt (fun t _=>x t) (m.intervalIntegrable u (1/2)),z,zero_sub]
 have r:u*f u≤g u:=by
  rw[←G,show u*f u=∫ _ in (0:ℝ)..u,f u by simp];exact iMo l iIc
   (m.intervalIntegrable 0 u) fun t n=>c ⟨n.1,n.2.trans k⟩ ⟨l,k⟩ n.2
 have N : -g u≤(1/2-u)*f u:=by
  rw[←F,show(1/2-u)*f u=∫ _ in u..(1/2),f u by simp];exact iMo k (m.intervalIntegrable u (1/2))
   iIc fun t n=>c ⟨l,k⟩ ⟨l.trans n.1,n.2⟩ n.1
 have O:f u<0:=neg_of_mul_neg_right (lt_of_le_of_lt r y) p.le;nlinarith
private lemma jJ {m : ℕ} (B : 5 ≤ m) {x : E2} (z : ∀ n : ℤ, (1 : ℝ) / m ≤ |x 0 - n|) :
 qH m x≤1+1/(m:ℝ):=by
 have f:(0:ℝ)<m:=cast_pos.mpr (by omega)
 let n:ℤ:=round (x 0);have b : |x 0-n|≤1/2:=abs_sub_round (x 0);have l:(1:ℝ)/m≤|x 0-n|:=z n
 have g:2/(m:ℝ)≤sin (π*|x 0-n|) :=
  (by
   rw[show(2:ℝ)/m=2*(1/m) by ring];linarith :
   2/(m:ℝ)≤2*|x 0-n|).trans (kO (aNn _) b)
 have c:cos (π*x 0)^2≤exp (-4/(m:ℝ)^2):=by
  have h1:cos (π*x 0)^2=1-sin (π*|x 0-n|)^2:=by
   have r:=zN (π*(x 0-n)) n 1;simp only[Nat.mul_one,show π*(x 0-n)+n*π=π*x 0 by ring] at r
   rw[r,←Real.cos_abs (π*(x 0-n)),abs_mul,abs_of_pos pi_pos,cos_sq']
  have s:(2/(m:ℝ))^2≤sin (π*|x 0-n|)^2 :=sq_le_sq' (by linarith[show(0:ℝ)≤2/m by positivity]) g
  refine(by
   linarith[show(2/(m:ℝ))^2=4/(m:ℝ)^2 by ring] :
   cos (π*x 0)^2≤1-4/(m:ℝ)^2).trans ?_
  have he:=add_one_le_exp (-(4/(m:ℝ)^2));rw[neg_div];linarith
 have h2:cos (π*x 0)^(2*m^3)≤exp (-4*(m:ℝ)):=by
  rw[pow_mul];refine(pow_le_pow_left₀ (sqN _) c (m^3)).trans ?_
  rw[←exp_nat_mul];refine exp_le_exp.mpr (le_of_eq ?_);push_cast;field_simp[f.ne']
 have h:(m:ℝ)^4≤exp (4*(m:ℝ)):=by
  have a:=Real.sum_le_exp_of_nonneg (by positivity:0≤4*(m:ℝ)) 5
  simp only[sum_range_succ,sum_range_zero,Nat.factorial] at a;push_cast at a
  have y:(5:ℝ)≤m:=by exact_mod_cast B
  nlinarith[sqN (m:ℝ),pow_pos f 3]
 have p:(m:ℝ)^3*cos (π*x 0)^(2*m^3)≤1/(m:ℝ):=by
  calc (m:ℝ)^3*cos (π*x 0)^(2*m^3)
  ≤(m:ℝ)^3*exp (-4*(m:ℝ)):=mlL h2 (by positivity)
   _=(m:ℝ)^3/exp (4*(m:ℝ)):=by rw[neg_mul,exp_neg,div_eq_mul_inv]
   _≤(m:ℝ)^3/(m:ℝ)^4 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h
   _=1/(m:ℝ):=by field_simp[f.ne']
 unfold qH;have k:1-cos ((m:ℝ)*π*x 1)^(2*m^8)≤1:=by
  have hc:0≤cos ((m:ℝ)*π*x 1)^(2*m^8):=by rw[pow_mul];positivity
  linarith
 have q:(m:ℝ)^3*cos (π*x 0)^(2*m^3) *(1-cos ((m:ℝ)*π*x 1)^(2*m^8)) ≤(m:ℝ)^3*cos (π*x 0)^(2*m^3) :=
  mul_le_of_le_one_right (mlN (by positivity) (by rw[pow_mul];positivity)) k
 linarith
private def zi (m : ℕ) : qB qr := k8 (fun x=>qH m x^2) (fun _=>0) (fun _=>1) ((x7 m).pow 2) cd0 cd0
  (fun x a b=>by rw[jr]) (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  fun x=>by have h:=z4 m x;exact⟨by positivity,by nlinarith⟩
private lemma z5 {f : qB qr} {g : E2 → ℝ}
 (n : ∀ x, 1 ≤ g x) (l : ∀ x (u : E2), f.inner (qd x) u u = g x ^ 2 * u 0 ^ 2 + u 1 ^ 2)
 (a b : E2) {C : ℝ} (hC : 1 ≤ C)
 (hbd : ∀ t ∈ Icc (0 : ℝ) 1, b 0 - a 0 = 0 ∨ g (a + t • (b - a)) ≤ C) :
 ql f (qd a) (qd b)≤C*‖b-a‖:=by
 let c:ℝ→E2:=fun t=>a+t•(b-a);have r:ContDiff ℝ ∞ c:=cd0.add (cdi.smul cd0)
 have k:ContMDiff I1 I2 ∞ (qd∘c) :=zm.comp (contMDiff_iff_contDiff.mpr r)
 have G:(qd∘c) 0=qd a:=by simp[c]
 have h1:(qd∘c) 1=qd b:=by simp[c]
 refine(G▸h1▸zv f k).trans ?_
 refine(iMo z01 ((qz (f) k).intervalIntegrable 0 1)
  (iIc (μ:=volume) (c:=C*‖b-a‖)) fun t E=>?_).trans (by simp)
 rw[xX r t];have m:deriv c t=b-a:=by simpa[c] using(((dId t).smul_const (b-a)).const_add a).deriv
 rw[m];have h:(f).inner (qd (c t)) (b-a) (b-a) =
  g (c t)^2*(b-a) 0^2+(b-a) 1^2:=by
  exact l (c t) (b-a)
 rw[zF,show C*√((b-a) 0^2+(b-a) 1^2) =√(C ^ 2*((b-a) 0^2+(b-a) 1^2)) by
   rw[sqrt_mul (sqN C),sqrt_sq (by linarith)]]
 refine srL ?_
 change (f).inner (qd (c t)) (b-a) (b-a)≤_;rw[h];have z:1≤C ^ 2:=by nlinarith
 rcases hbd t E with q | F
 · have B:(b-a) 0=0:=q;rw[B];nlinarith[sqN ((b-a) 1)]
 · have y:=n (c t);have p:g (c t)≤C:=F;have s:g (c t)^2≤C ^ 2:=sq_le_sq' (by linarith) p
   nlinarith[sqN ((b-a) 0),sqN ((b-a) 1)]
private lemma v7 {m : qB qr} {f : E2 → ℝ} (h : Continuous f)
 (k : ∀ x, 1 ≤ f x) (g : ∀ x (u : E2), m.inner (qd x) u u = f x ^ 2 * u 0 ^ 2 + u 1 ^ 2)
 (a b : E2) {C : ℝ} (n : 1 ≤ C)
 (hbd : ∀ t ∈ Ioo (0 : ℝ) 1, f (a + t • (b - a)) ≤ C) :
 ql m (qd a) (qd b)≤C*‖b-a‖:=by
 let p:ℝ→ℝ:=fun t=>f (a+t•(b-a));have c:Continuous p:=h.comp (cc0.add (ci0.smul cc0))
 refine z5 k g a b n fun s l=>.inr ?_
 by_cases hs0:s=0
 · subst hs0;exact le_of_tendsto (x:=𝓝[>] 0) (c.continuousAt.mono_left inf_le_left)
    (evM (Ioo_mem_nhdsGT z1p) fun u hu=>hbd u hu)
 · by_cases hs1:s=1
   · subst hs1;exact le_of_tendsto (x:=𝓝[<] 1) (c.continuousAt.mono_left inf_le_left)
      (evM (Ioo_mem_nhdsLT z1p) fun u hu=>hbd u hu)
   · exact hbd s ⟨lLN l.1 (nSy hs0),lLN l.2 hs1⟩
private lemma j1 {a b : E2} (z : |b 0 - a 0| ≤ 1 / 2)
 (y : |b 1 - a 1| ≤ 1 / 2) : ‖b - a‖ ≤ ql qn (qd a) (qd b) := by
 refine le_csInf (let ⟨γ,k,B,h1⟩:=za (qd a) (qd b);⟨_,γ,k,B,h1,rfl⟩) ?_
 rintro _ ⟨γ,k,B,h1,rfl⟩;obtain⟨f,h,p,g⟩:=vL k a B.symm
 obtain⟨s,r,O⟩:=qh.mp ((g 1 ⟨z01,le_rfl⟩).trans h1)
 have c:∀(d:ℝ) (n:ℤ),|d|≤1/2→d^2≤(d+n)^2:=fun d n hd=>by
  by_cases hn0:n=0
  · simp[hn0]
  · have N:(1:ℝ)≤|(n:ℝ)|:=by exact_mod_cast one_le_abs hn0
    have h2:=abs_sub_abs_le_abs_sub (n:ℝ) (-d);rw[abs_neg,show(n:ℝ) - -d=d+n by ring] at h2
    nlinarith[sq_abs d,sq_abs (d+n),aNn d]
 have F:‖b-a‖≤‖f 1-a‖:=by
  have x:f 1-a=(b-a)+qa s r:=by rw[show b-a+qa s r=b-a+(f 1-b) by rw[O]];abel
  have M:‖b-a‖ ^ 2=(b 0-a 0)^2+(b 1-a 1)^2:=by simpa using qJ (b-a)
  have G:‖f 1-a‖ ^ 2=(b 0-a 0+s)^2+(b 1-a 1+r)^2:=by rw[x];simpa[qa] using qJ ((b-a)+qa s r)
  have E:=add_le_add (c _ s z) (c _ r y);exact le_of_sq_le_sq (by linarith) (nNg _)
 have q:f 1-f 0=∫ t in 0..1,deriv f t :=(iFt (fun t _=>(h.differentiable qe t).hasDerivAt)
   (((h.of_le (by simp):ContDiff ℝ 1 f).continuous_deriv le_rfl).intervalIntegrable 0 1)).symm
 have l:‖f 1-a‖≤∫ t in 0..1,‖deriv f t‖:=by
  rw[←p,q];exact norm_integral_le_integral_norm z01
 have m:xD qn γ=∫ t in 0..1,‖deriv f t‖:=by
  rw[kK qn h g];refine iCg fun t _=>?_;let v:=deriv f t;rw[zF]
  exact cAg sqrt (by change (1:ℝ)*(v 0*v 0)+0*_+1*(v 1*v 1)=v 0^2+v 1^2;ring)
 linarith
private lemma vU {gm : qB qr} {W_ : E2 → ℝ} {m : ℕ} (hm : 5 ≤ m)
 {δ : ℝ} (af : 0 ≤ δ) (ap : Continuous W_) (M : ∀ x, 1 ≤ W_ x)
 (G : ∀ x (u : E2), gm.inner (qd x) u u = W_ x ^ 2 * u 0 ^ 2 + u 1 ^ 2)
 (Y : ∀ x, (∀ n : ℤ, 1 / (m : ℝ) ≤ |x 0 - (n : ℝ)|) → W_ x ≤ 1 + δ)
 (ak : ∀ ao : ℝ, ∀ k : ℤ, W_ (e2 ao ((k : ℝ) / m)) = 1) (p q : qr) :
 ql qn p q≤ql gm p q ∧ql gm p q≤ql qn p q+(δ+3/(m:ℝ)):=by
 refine⟨by
  simpa using vY (c:=1) z01 (fun r u=>by
   obtain⟨x,rfl⟩:=qRp r;let u':E2:=u
   change _≤1^2*gm.inner (qd x) u' u';rw[G x u'];change (1:ℝ)*(u' 0*u' 0)+0*_+1*(u' 1*u' 1)≤_
   have:1≤W_ x^2:=by nlinarith[M x]
   nlinarith[sqN (u' 0),sqN (u' 1)]) p q,?_⟩
 have ab:(0:ℝ)<m:=cast_pos.mpr (by omega);obtain⟨a,rfl⟩:=qRp p;obtain⟨b0,rfl⟩:=qRp q
 obtain⟨Q,P,aj,a0⟩:=jt (b0-a);let b:E2:=b0-qa Q P
 change ql (gm) (qd a) (qd b0)≤ql qn (qd a) (qd b0)+(δ+3/(m:ℝ))
 rw[←(qh.mpr ⟨-Q,-P,qf (by simp[b,qa]) (by simp[b,qa])⟩ : qd b=qd b0)]
 have a3 : |b 0-a 0|≤1/2:=by simpa[b,qa,show b0 0-Q-a 0=b0 0-a 0-Q by ring] using aj
 have a2 : |b 1-a 1|≤1/2:=by simpa[b,qa,show b0 1-P-a 1=b0 1-a 1-P by ring] using a0
 have aq:‖b-a‖≤1:=by
  rw[zF];refine Real.sqrt_le_one.mpr ?_
  simp only[pSA];nlinarith[sq_abs (b 0-a 0),sq_abs (b 1-a 1),aNn (b 0-a 0),aNn (b 1-a 1)]
 have an:‖b-a‖≤ql qn (qd a) (qd b):=j1 a3 a2;let f:ℝ→E2:=fun t=>a+t•(b-a);let C:ℝ:=1+δ
 have ae:1≤C:=by linarith
 by_cases hhit:∃ t∈Icc (0:ℝ) 1,∃ n:ℤ,|(f t) 0-n| < 1/(m:ℝ)
 · obtain⟨t0,F,n,ay⟩:=hhit
   have h1m:(1:ℝ)/m≤1/5 :=one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
   have V:∀ t∈Icc (0:ℝ) 1,∀ U:ℤ,U≠n→(1:ℝ)/m≤|(f t) 0-U|:=by
    intro t ht U az;have hnn:(1:ℝ)≤|(n:ℝ)-U|:=by exact_mod_cast one_le_abs (sub_ne_zero.mpr az.symm)
    have hdt : |t-t0|≤1 :=abs_le.mpr ⟨by linarith[ht.1,F.2],by linarith[ht.2,F.1]⟩
    have aw : |(f t) 0-(f t0) 0|≤1/2:=by
     rw[show(f t) 0-(f t0) 0=(t-t0)*(b 0-a 0) by simp[f];ring,abs_mul];nlinarith[aNn (b 0-a 0)]
    have h1:=abs_add_le ((n:ℝ)-(f t0) 0) ((f t0) 0-(f t) 0)
    have h2:=abs_add_le ((n:ℝ)-(f t) 0) ((f t) 0-U)
    rw[aSC ((n:ℝ)) ((f t0) 0),aSC ((f t0) 0) ((f t) 0),
     show(n:ℝ)-(f t0) 0+((f t0) 0-(f t) 0)=n-(f t) 0 by ring] at h1
    rw[show(n:ℝ)-(f t) 0+((f t) 0-U)=n-U by ring] at h2;linarith
   let B:Set ℝ:={t∈Icc (0:ℝ) 1 | |(f t) 0-n|≤1/(m:ℝ)};have ag:B.Nonempty:=⟨t0,F,ay.le⟩
   have am:BddBelow B:=⟨0,fun _ h=>h.1.1⟩;have ar:BddAbove B:=⟨1,fun _ h=>h.1.2⟩
   have ah:IsClosed B:=cIc.inter (isClosed_le
    ((cc0.add (ci0.mul cc0)).sub cc0).abs
    cc0)
   let E:=sInf B;let y:=sSup B;have z:E∈B:=ah.csInf_mem ag am;have s:y∈B:=ah.csSup_mem ag ar
   have X:E≤y:=csInf_le am s;have ad:∀ t∈Icc (0:ℝ) 1,t<E→W_ (f t)≤C:=fun t ht al =>
    Y _ fun U=>by
     by_cases h:U=n
     · subst h;by_contra aa;exact not_le.mpr al (csInf_le am ⟨ht,(not_le.mp aa).le⟩)
     · exact V t ht U h
   have ac:∀ t∈Icc (0:ℝ) 1,y<t→W_ (f t)≤C:=fun t ht a1 =>
    Y _ fun U=>by
     by_cases h:U=n
     · subst h;by_contra aa;exact not_le.mpr a1 (le_csSup ar ⟨ht,(not_le.mp aa).le⟩)
     · exact V t ht U h
   let g:=f E;let l:=f y;let k:ℤ:=round ((m:ℝ)*g 1);let yg:ℝ:=(k:ℝ)/m
   have hyg : |g 1-yg|≤1/(2*(m:ℝ)):=by
    have h:=abs_sub_round ((m:ℝ)*g 1)
    rw[show g 1-yg=((m:ℝ)*g 1-k)/m by dsimp[yg];field_simp[ab.ne'],
     abs_div,abs_of_pos ab,div_le_iff₀ ab]
    have he:1/(2*(m:ℝ))*m=1/2:=by field_simp[ab.ne']
    linarith
   let N:=e2 (g 0) yg;let S:=e2 (l 0) yg;have hs1:ql (gm) (qd a) (qd g)≤C*(E*‖b-a‖):=by
    by_cases htm0:E=0
    · simp[g,f,htm0,j3]
    · have ai:0<E:=lLN z.1.1 (nSy htm0)
      have hn:‖g-a‖=E*‖b-a‖:=by simp[g,f,norm_smul,norm_of_nonneg z.1.1]
      rw[←hn];refine v7 ap M G a g ae fun u hu=>?_;rw[show a+u•(g-a)=f (u*E) by simp[g,f,smul_smul]]
      exact ad (u*E) ⟨mlN hu.1.le z.1.1,(mul_le_of_le_one_left z.1.1 hu.2.le).trans z.1.2⟩
       (mul_lt_of_lt_one_left ai hu.2)
   have hs2:ql (gm) (qd g) (qd N)≤1/(2*(m:ℝ)):=by
    have h:=z5 M G g N le_rfl fun _ _=>.inl (by simp[N])
    have hn:‖N-g‖=|g 1-yg|:=by rw[zF];simp[N,sqrt_sq_eq_abs,aSC]
    linarith
   have hs3:ql (gm) (qd N) (qd S)≤2/(m:ℝ):=by
    have h:=z5 M G N S le_rfl fun t _=>.inr (by
     rw[show N+t•(S-N)=e2 (g 0+t*(l 0-g 0)) ((k:ℝ)/m) from qf (by simp[N,S]) (by simp[N,S,yg]),ak])
    have hn:‖S-N‖=|l 0-g 0|:=by rw[zF];simp[N,S,sqrt_sq_eq_abs]
    have ax:=abs_add_le (l 0-n) (n-g 0)
    rw[show l 0-(n:ℝ)+(n-g 0)=l 0-g 0 by ring,
     aSC (n:ℝ) (g 0)] at ax
    linarith[z.2,s.2,show(1:ℝ)/m+1/m=2/m by ring]
   have hs4:ql (gm) (qd S) (qd l) ≤(y-E)*‖b-a‖ + 1/(2*(m:ℝ)):=by
    have h:=z5 M G S l le_rfl fun _ _=>.inl (by simp[S])
    have hn:‖l-S‖=|l 1-yg|:=by rw[zF];simp[S,sqrt_sq_eq_abs]
    have h1:=abs_add_le (l 1-g 1) (g 1-yg);rw[show l 1-g 1+(g 1-yg)=l 1-yg by ring] at h1
    have h2 : |l 1-g 1|≤(y-E)*‖b-a‖:=by
     rw[show l 1-g 1=(y-E)*(b 1-a 1) by simp[l,g,f];ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr X)]
     refine mlL ?_ (sub_nonneg.mpr X)
     have hq:=qJ (b-a);simp only[pSA] at hq
     exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith[sqN (b 0-a 0)]) (nNg _))
    linarith
   have hs5:ql (gm) (qd l) (qd b)≤C*((1-y)*‖b-a‖):=by
    by_cases htp1:y=1
    · simp[l,f,htp1,j3]
    · have au:y<1:=lLN s.1.2 htp1;have hn:‖b-l‖=(1-y)*‖b-a‖:=by
       rw[show b-l=(1-y)•(b-a) by dsimp[l,f];module,
        norm_smul,norm_of_nonneg (sub_nonneg.mpr s.1.2)]
      rw[←hn];refine v7 ap M G l b ae fun u hu=>?_
      rw[show l+u•(b-l)=f (y+u*(1-y)) by dsimp[l,f];module];have O:0<1-y:=by linarith[s.1.2,s.2]
      have hud:0<u*(1-y):=mul_pos hu.1 O;have a4:u*(1-y)≤1-y:=mul_le_of_le_one_left O.le hu.2.le
      exact ac _ ⟨by linarith[s.1.1],by linarith⟩ (by linarith)
   have a5:(y-E)*‖b-a‖≤C*((y-E)*‖b-a‖) :=le_mul_of_one_le_left (mlN (sub_nonneg.mpr X) (nNg _)) ae
   have av:C*(E*‖b-a‖)+C*((y-E)*‖b-a‖)+C*((1-y)*‖b-a‖) =‖b-a‖ + δ*‖b-a‖:=by dsimp[C];ring
   have hex:δ*‖b-a‖≤δ:=mul_le_of_le_one_right af aq
   have h4m:1/(2*(m:ℝ))+2/(m:ℝ)+1/(2*(m:ℝ))+δ =δ+3/(m:ℝ):=by field_simp[ab.ne'];ring
   linarith[zj gm (qd a) (qd g) (qd b),zj gm (qd g) (qd N) (qd b),zj gm (qd N) (qd S) (qd b),
    zj gm (qd S) (qd l) (qd b)]
 · have h:=z5 M G a b ae fun t ht=>.inr (Y _ fun n=>not_lt.mp fun al=>hhit ⟨t,ht,n,al⟩)
   have h1:δ*‖b-a‖≤δ:=mul_le_of_le_one_right af aq;have h2:(0:ℝ)≤3/m:=by positivity
   dsimp[C] at h;linarith
private lemma jn {m : ℕ} (a : 5 ≤ m) (p q : qr) : ql qn p q≤ql (zi m) p q ∧
  ql (zi m) p q≤ql qn p q+4/(m:ℝ):=by
 have h:=vU (gm:=zi m) a (δ:=1/(m:ℝ)) (by positivity) (x7 m).continuous (z4 m) (fun(x u:E2)=>by
   change qH m x^2*(u 0*u 0)+0*_+1*(u 1*u 1)=_;ring)
  (fun _ b=>jJ a b) (wk (by omega)) p q
 exact⟨h.1,h.2.trans_eq (by ring)⟩
private lemma zP {w g : ℝ → ℝ} (l : Continuous w) (m : Continuous g) (a : ∀ t, 0 < w t) :
 (∫ t in 0..1,g t)^2 ≤(∫ t in 0..1,w t*g t^2)*(∫ t in 0..1,(w t)⁻¹):=by
 set A:=∫ t in 0..1,w t*g t^2;set B:=∫ t in 0..1,(w t)⁻¹;set I:=∫ t in 0..1,g t
 have b:Continuous (fun t=>(w t)⁻¹):=l.inv₀ fun t=>(a t).ne'
 have k:0<B:=integral_pos z1p b.continuousOn
  (fun t _=>(inv_pos.mpr (a t)).le) ⟨0,⟨le_rfl,z01⟩,inv_pos.mpr (a 0)⟩
 have p:0≤∫ t in 0..1,(w t*(B*g t)^2-2*B*I*g t+I^2*(w t)⁻¹) :=
  iNn z01 fun t _=>by
   have n:=a t
   rw[show w t*(B*g t)^2-2*B*I*g t+I^2*(w t)⁻¹ =(w t*(B*g t)-I)^2*(w t)⁻¹ by field_simp[n.ne'];ring]
   positivity
 have f:IntervalIntegrable (fun t=>w t*(B*g t)^2) volume 0 1 :=
  (l.mul ((cc0.mul m).pow 2)).intervalIntegrable 0 1
 have c:IntervalIntegrable (fun t=>2*B*I*g t) volume 0 1 :=
  (cc0.mul m).intervalIntegrable 0 1
 have h:IntervalIntegrable (fun t=>I^2*(w t)⁻¹) volume 0 1 :=
  (cc0.mul b).intervalIntegrable 0 1
 rw[integral_add (f.sub c) h,integral_sub f c,
  show(fun t=>w t*(B*g t)^2)=fun t=>B^2*(w t*g t^2) by ext t;ring,
  iCl,
  show(fun t=>2*B*I*g t)=fun t=>(2*B*I)*g t by ext t;ring,
  iCl,iCl] at p
 exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith:0≤B*(A*B-I^2)) k)
private lemma zG {f : ℝ → ℝ} (a : Continuous f) (h : Periodic f 1) {k : ℤ} (r : k ≠ 0) :
 (∫ t in 0..1,f ((k:ℝ)*t))=∫ t in 0..1,f t:=by
 have b:∀ n:ℕ,0<n→(∫ t in 0..1,f ((n:ℝ)*t))=∫ t in 0..1,f t :=
  fun n l=>by
   have g:(0:ℝ)<n:=cast_pos.mpr l;rw[integral_comp_mul_left f g.ne',mul_zero,mul_one]
   have c:∀ j:ℕ,(∫ u in (0:ℝ)..(j:ℝ),f u) =(j:ℝ)*∫ t in 0..1,f t:=fun j=>by
    induction j with
    | zero=>simp
    | succ j q =>
      rw[Nat.cast_succ,←iAj (a.intervalIntegrable 0 j) (a.intervalIntegrable j (j+1)),
       q,qL a h j];ring
   rw[c n,smul_eq_mul,inv_mul_cancel_left₀ g.ne']
 rcases lt_or_gt_of_ne r with m | p
 · obtain⟨n,rfl⟩:∃ n:ℕ,k=-(n:ℤ):=⟨(-k).natAbs,by omega⟩;have l:0<n:=by omega
   have hcast:(∫ t in 0..1,f (((-(n:ℤ):ℤ):ℝ)*t))=∫ u in (-1:ℝ)..0,f ((n:ℝ)*u):=by
    simpa[Int.cast_neg,Int.cast_natCast,neg_mul,mul_neg] using
     (integral_comp_neg (fun u=>f (-(n:ℝ)*u)) (a:=(-1:ℝ)) (b:=0)).symm
   have hpn:Periodic (fun u=>f ((n:ℝ)*u)) 1:=fun u=>by
    change f ((n:ℝ)*(u+1))=_;rw[mul_add,mul_one];simpa using h.nat_mul n ((n:ℝ)*u)
   rw[hcast,
    show(∫ u in (-1:ℝ)..0,f ((n:ℝ)*u))=∫ u in 0..1,f ((n:ℝ)*u) by
     simpa using qL (a.comp (cc0.mul ci0)) hpn (-1),
    b n l]
 · obtain⟨n,rfl⟩:∃ n:ℕ,k=(n:ℤ):=⟨k.natAbs,by omega⟩;exact_mod_cast b n (by omega)
private lemma j0 {m : ℕ} (X : 5 ≤ m) {x : ℝ} (S : |x| ≤ 1 / (6 * ((m : ℝ) * √m))) :
 (∫ y in 0..1,(qH m (e2 x y))⁻¹)≤6/(m:ℝ)^3:=by
 have g:(0:ℝ)<m:=cast_pos.mpr (by omega);have G:(5:ℝ)≤m:=by exact_mod_cast X
 let n:ℝ:=1/(6*((m:ℝ)*√m))
 have E:n^2=1/(36*(m:ℝ)^3):=by dsimp[n];field_simp[g.ne',(sqrt_pos.mpr g).ne'];rw[sq_sqrt g.le];ring
 set l:=cos (π*x)^(2*m^3) with r;have N:(1:ℝ)/2≤l:=by
  have U:sin (π*x)^2≤(π*n)^2:=by
   exact sq_le_sq.mpr (by
    have M:0<n:=by positivity
    rw[abs_of_pos (mul_pos pi_pos M)]
    exact(jO _).trans (by rw[abs_mul,abs_of_pos pi_pos];exact mlL S pi_pos.le))
  have B:(m:ℝ)^3*sin (π*x)^2≤1/2 :=
   (mlL U (by positivity)).trans (by rw[mul_pow,E];field_simp[g.ne'];nlinarith[pi_le_four,pi_pos])
  have hb:=one_add_mul_le_pow (a:=-sin (π*x)^2) (by linarith[sin_sq_le_one (π*x)]) (m^3)
  rw[show l=(1-sin (π*x)^2)^m^3 by rw[r,pow_mul,cos_sq']]
  simp only[cast_pow,mul_neg,←sub_eq_add_neg] at hb;linarith[B]
 let ϕ : ℝ→ℝ:=fun u=>(1+(m:ℝ)^3*l*(1-cos (π*u)^(2*m^8)))⁻¹
 have hϕ1:∀ u,1≤1+(m:ℝ)^3*l*(1-cos (π*u)^(2*m^8)) :=
  fun u=>by
   have:cos (π*u)^(2*m^8)≤1:=by rw[pow_mul];exact pow_le_one₀ (sqN _) (cos_sq_le_one _)
   nlinarith[mlN (show(0:ℝ)≤(m:ℝ)^3 by positivity) (show 0≤l by linarith),mlN (mlN
    (show(0:ℝ)≤(m:ℝ)^3 by positivity) (show 0≤l by linarith)) (show 0≤1-cos (π*u)^(2*m^8) by
     linarith)]
 have hϕc:Continuous ϕ:=Continuous.inv₀ (by fun_prop) fun u=>by linarith[hϕ1 u]
 have hϕp:Periodic ϕ 1:=fun u=>by
  dsimp[ϕ];congr 4;simpa only[mul_add,mul_one,one_mul,Int.cast_one] using zN (π*u) 1 (m^8)
 have s:(∫ y in 0..1,(qH m (e2 x y))⁻¹)=2*∫ u in (0:ℝ)..(1/2),ϕ u:=by
  have heq:(fun y=>(qH m (e2 x y))⁻¹)=fun y=>ϕ ((m:ℤ)*y):=funext fun y=>by
   dsimp[qH,ϕ,l];simp[mul_comm (m:ℝ),mul_assoc,mul_left_comm]
  rw[heq,zG hϕc hϕp (by exact_mod_cast (show m≠0 by omega)),
   ←qL hϕc hϕp (-1/2),show(-1/2:ℝ)+1=1/2 by norm_num,
   ←iAj (hϕc.intervalIntegrable _ 0) (hϕc.intervalIntegrable 0 _)]
  have P:(∫ u in (-1/2:ℝ)..0,ϕ u)=∫ u in (0:ℝ)..(1/2),ϕ u:=by
   rw[show(-1/2:ℝ)=-(1/2) by norm_num]
   simpa[ϕ,mul_neg,cos_neg] using(integral_comp_neg ϕ (a:=(0:ℝ)) (b:=1/2)).symm
  linarith
 set k:ℝ:=1/(m:ℝ)^3;have f:0<k:=by positivity
 have q:k≤1/2:=by
  rw[div_le_iff₀ (by positivity)];nlinarith[pow_le_pow_left₀ (by norm_num:(0:ℝ)≤5) G 3]
 have z:∀ u∈Icc k (1/2),ϕ u≤4/(m:ℝ)^3:=fun u hu=>by
  have O:4/(m:ℝ)^6≤sin (π*u)^2:=by
   rw[show 4/(m:ℝ)^6=(2*k)^2 by dsimp[k];ring];have F:=kO (f.le.trans hu.1) hu.2
   exact sq_le_sq' (by linarith[f,hu.1,F]) ((by linarith[hu.1]:2*k≤2*u).trans F)
  have Q:cos (π*u)^(2*m^8)≤1/2:=by
   rw[pow_mul]
   refine(pow_le_pow_left₀ (sqN _) ((by
    linarith[cos_sq' (π*u)] :
    cos (π*u)^2≤1-4/(m:ℝ)^6).trans
     (show 1-4/(m:ℝ)^6≤exp (-(4/(m:ℝ)^6)) by
     set t:=4/(m:ℝ)^6;linarith[add_one_le_exp (-t)])) (m^8)).trans ?_
   rw[←exp_nat_mul,show((m^8:ℕ):ℝ) * -(4/(m:ℝ)^6)=-(4*(m:ℝ)^2) by
    push_cast;field_simp[g.ne'],exp_neg]
   exact inv_le_of_inv_le₀ (by norm_num) (by nlinarith[add_one_le_exp (4*(m:ℝ)^2),G])
  have V:(1:ℝ)/4≤l*(1-cos (π*u)^(2*m^8)):=by nlinarith
  exact(inv_anti₀ (by positivity) (by nlinarith[mlL V (show(0:ℝ)≤(m:ℝ)^3 by positivity)])).trans_eq
   (inv_div _ _)
 rw[s,←iAj (hϕc.intervalIntegrable 0 k) (hϕc.intervalIntegrable k (1/2))]
 have h1:=(iMo f.le (hϕc.intervalIntegrable 0 k)
  (iIc (c:=(1:ℝ))) fun u _=>inv_le_one_of_one_le₀ (hϕ1 u)).trans_eq (by
   rw[integral_const,sub_zero,smul_eq_mul,mul_one])
 have h2:(∫ u in k..(1/2),ϕ u)≤1/2*(4/(m:ℝ)^3):=by
  refine(iMo q (hϕc.intervalIntegrable k (1/2))
   (iIc (c:=4/(m:ℝ)^3)) fun u hu=>z u hu).trans ?_
  rw[integral_const,smul_eq_mul];exact mlR (by linarith) (by positivity)
 have:2*(k+1/2*(4/(m:ℝ)^3))=6/(m:ℝ)^3:=by dsimp[k];ring
 linarith
private lemma jp {m : ℕ} (hm : 5 ≤ m) {v : E2 → ℝ} (hv : ContDiff ℝ ∞ v)
 (b : ℝ) (l : ∀ x, v (x + e2 0 1) = v x + b)
 (r : ∃ a : ℝ, ∀ x, v (x + e2 1 0) = v x + a) :
 b^2*((m:ℝ)*√m/18)≤qW (zi m) v:=by
 have k:(0:ℝ)<m:=cast_pos.mpr (by omega);have hm5:(5:ℝ)≤m:=by exact_mod_cast hm
 let h:ℝ:=1/(6*((m:ℝ)*√m));have ad:h^2=1/(36*(m:ℝ)^3):=by
  dsimp[h];field_simp[k.ne',(sqrt_pos.mpr k).ne'];rw[sq_sqrt k.le];ring
 have s:h<1/2:=by
  dsimp[h];rw[div_lt_iff₀ (by positivity)];nlinarith[one_le_sqrt.mpr (show(1:ℝ)≤m by linarith)]
 have F:∀ x:ℝ,|x|≤h →(∫ y in 0..1,(qH m (e2 x y))⁻¹)≤6/(m:ℝ)^3:=fun _ hx=>j0 hm hx
 have M:=(qC (n:=∞) cd1 cd2).continuous
 have G:Continuous (fun w:ℝ×ℝ=>q2 (zi m) v (e2 w.1 w.2)) :=(zq (zi m) hv).comp M
 have U:Continuous (fun w:ℝ×ℝ=>fderiv ℝ v (e2 w.1 w.2) (e2 0 1)) :=
  (cAp ℝ ℝ (e2 0 1)).continuous.comp
   (((hv.of_le (by simp):ContDiff ℝ 1 v).continuous_fderiv one_ne_zero).comp M)
 have P:∀ x:ℝ,|x|≤h→b^2*((m:ℝ)^3/6) ≤∫ y in 0..1,q2 (zi m) v (e2 x y):=fun x hx=>by
  have E:Continuous (fun y=>fderiv ℝ v (e2 x y) (e2 0 1)):=U.comp (cc0.prodMk ci0)
  have O:(∫ y in 0..1,fderiv ℝ v (e2 x y) (e2 0 1))=b:=by
   rw[iFt (fun y _=>by
    simpa[comp_def] using ((hv.differentiable qe (e2 x y)).hasFDerivAt.comp y (z7 x y)).hasDerivAt)
    (E.intervalIntegrable 0 1)]
   have hp:=l (e2 x 0);rw[show e2 x 0+e2 0 1=e2 x 1 from qf (by simp) (by simp)] at hp;linarith
  have S:Continuous (fun y=>qH m (e2 x y)):=(x7 m).continuous.comp (q3 cc0 ci0)
  have V:=zP S E fun y=>lLe z1p (z4 m (e2 x y));rw[O] at V
  have B:=iNn (μ:=volume) z01 fun y _=>mlN (le_trans z01 (z4 m (e2 x y)))
    (sqN (fderiv ℝ v (e2 x y) (e2 0 1)))
  have ab:b^2*((m:ℝ)^3/6) ≤∫ y in 0..1,qH m (e2 x y)*(fderiv ℝ v (e2 x y) (e2 0 1))^2:=by
   simpa[div_eq_mul_inv] using(div_le_iff₀ (show(0:ℝ)<6/(m:ℝ)^3 by positivity)).mpr
    (V.trans (mlL (F x hx) B))
  refine ab.trans (iMo z01
   ((S.mul (E.pow 2)).intervalIntegrable 0 1)
   ((G.comp (prodMk_right x)).intervalIntegrable 0 1) fun y _=>?_)
  have X:0<qH m (e2 x y):=lLe z1p (z4 m _);dsimp only[q2]
  have hE:xe (zi m) (e2 x y)=qH m (e2 x y)^2:=by change (qM _ 0 1 (e2 1 0)) (e2 1 0)=_;simp[qM]
  have hF:xF (zi m) (e2 x y)=0:=by change (qM _ 0 1 (e2 1 0)) (e2 0 1)=_;simp[qM]
  have hG:x1 (zi m) (e2 x y)=1:=by change (qM _ 0 1 (e2 0 1)) (e2 0 1)=_;simp[qM]
  rw[hE,hF,hG,show √(qH m (e2 x y)^2*1-0^2)=qH m (e2 x y) by simp[sqrt_sq X.le],le_div_iff₀ X]
  linarith[sqN (fderiv ℝ v (e2 x y) (e2 1 0))]
 let Ix:ℝ→ℝ:=fun x=>∫ y in 0..1,q2 (zi m) v (e2 x y)
 have g:Continuous Ix:=cPI (f:=fun x y=>q2 (zi m) v (e2 x y)) G 0 1;have Q:Periodic Ix 1:=fun x=>by
  obtain⟨a,ac⟩:=r;refine iCg fun y _=>?_
  rw[show e2 (x+1) y=e2 x y+qa 1 0 from qf (by simp[qa]) (by simp[qa])]
  exact jX (zi m) hv (fun z=>by simpa[qa] using ac z) (e2 x y)
 unfold qW
 rw[qt G,show(∫ x in 0..1,Ix x)=∫ x in (-1/2:ℝ)..(1/2),Ix x
  by simpa[show(-1/2:ℝ)+1=1/2 by norm_num] using(qL g Q (-1/2)).symm,
  ←iAj (g.intervalIntegrable _ (-h)) (g.intervalIntegrable (-h) _),
  ←iAj (g.intervalIntegrable (-h) h) (g.intervalIntegrable h _)]
 have B:∀{p q},p≤q→0≤∫ x in p..q,Ix x:=fun aa =>iNn aa fun x _ =>
   iNn z01 fun y _=>vQ _ v (e2 x y)
 have N:=iMo (show -h≤h by dsimp[h];linarith[show(0:ℝ)<h by positivity])
  (iIc (μ:=volume) (c:=b^2*((m:ℝ)^3/6))) (g.intervalIntegrable _ _)
  fun x hx=>P x (abs_le.mpr hx)
 simp only[integral_const,smul_eq_mul,sub_neg_eq_add] at N
 have heq:(h+h)*(b^2*((m:ℝ)^3/6))=b^2*((m:ℝ)*√m/18):=by
  dsimp[h];field_simp[k.ne',(sqrt_pos.mpr k).ne'];rw[sq_sqrt k.le];ring
 linarith[B (show -1/2≤-h by linarith),B s.le]
private lemma zV {X : Type} {f : ℕ → X → ℝ} {a : X → ℝ} {c : ℝ} (s : ℕ)
 (h : ∀ m x, a x ≤ f m x ∧ f m x ≤ a x + c / ((m + s : ℕ) : ℝ)) :
 TendstoUniformly f a atTop :=
 tendstoUniformly_iff.mpr fun b hε=>by
  filter_upwards[(tcN.div_atTop
   (tendsto_natCast_atTop_atTop.comp (tAN s))).eventually (gt_mem_nhds hε)]
   with m hm x
  change c/((m+s:ℕ):ℝ)<b at hm
  rw[rDE,abs_lt];exact⟨by linarith[(h m x).2,hm],by linarith[(h m x).1,hε]⟩
private lemma x3 {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] [Nonempty S] (ori : vb S)
 {b : ℕ → qB S} {h : qB S} {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
 (g : ∀ m (φ : Dif I2 I2 S S ∞) f, kN (b m) h φ f → a m ≤ f) :
 Tendsto (fun m=>zr ori (b m) h) atTop atTop ∧
 Tendsto (fun m=>ze ori (b m) h) atTop atTop:=by
 have c:Tendsto (fun m=>zr ori (b m) h) atTop atTop :=tendsto_atTop_atTop.mpr fun R =>
   (tendsto_atTop_atTop.mp ha (exp (2*R))).imp fun N l m c=>by
    have h1:=xW ori (le_max_left 1 (a m)) fun φ f _ k =>max_le k.1 (g m φ f k)
    have h2:=log_le_log (exp_pos (2*R)) ((l m c).trans (le_max_right 1 (a m)))
    rw[log_exp] at h2;linarith
 exact⟨c,tendsto_atTop_mono (fun m=>zy ori (b m) h) c⟩
private lemma wO : (∀ m p q,ql qn p q≤ql (zi (m+5)) p q ∧
  ql (zi (m+5)) p q≤ql qn p q+4/((m+5:ℕ):ℝ)) ∧
 TendstoUniformly (fun m (l:qr×qr)=>ql (zi (m+5)) l.1 l.2) (fun l:qr×qr=>ql qn l.1 l.2) atTop ∧
 (∀ h:qB qr,Tendsto (fun m=>zr qu (zi (m+5)) h) atTop atTop ∧
  Tendsto (fun m=>ze qu (zi (m+5)) h) atTop atTop):=by
 have hbd:∀ m p q,ql qn p q≤ql (zi (m+5)) p q ∧ql (zi (m+5)) p q≤ql qn p q+4/((m+5:ℕ):ℝ) :=
  fun m=>jn (by omega)
 refine⟨hbd,zV 5 (fun m l=>hbd m l.1 l.2),fun h=>?_⟩
 let P:ℝ:=max (qW h (· 0)) (qW h (· 1))+1;have hEh:0<P:=by
  have:0≤qW h (· 0):=iNn z01 fun y _ =>iNn z01 fun x _=>vQ h _ (e2 x y)
  linarith[le_max_left (qW h (· 0)) (qW h (· 1))]
 refine x3 qu (a:=fun m=>((m+5:ℕ):ℝ)/(18*P)) (Tendsto.atTop_div_const (by positivity)
   (tendsto_natCast_atTop_atTop.comp (tAN 5))) fun m φ K_ N=>?_
 have G:=kv N;obtain⟨Φ,O,p,q,r,s,Q,M,F,B,n,E,_,_,hd,k,g,_,_⟩ :=xy φ.symm;let d:=p*s-q*r
 have Y:(d:ℝ)^2=1:=by rcases hd with h1 | h1<;>simp[d,h1]
 have f:∀(i:Fin 2) (c c':ℤ),c≠0 →(∀ x,(O (x+e2 0 1)) i=(O x) i+(d:ℝ)*c) →
  (∀ x,(O (x+e2 1 0)) i=(O x) i+(d:ℝ)*c') →
  qW h (· i)≤P→((m+5:ℕ):ℝ)≤K_*(18*P) :=
  fun i c c' hc hy hx U=>by
   have X:=xS G Q M F B n E (qc i) fun a b=>⟨if i=0 then a else b,fun x=>by fin_cases i<;>simp[qa]⟩
   have V:=jp (m:=m+5) (by omega) ((qc i).comp M) ((d:ℝ)*c) hy ⟨(d:ℝ)*c',hx⟩
   have aa:(1:ℝ)≤((d:ℝ)*c)^2:=by
    rw[mul_pow,Y,one_mul];have:(1:ℝ)≤|(c:ℝ)|:=by exact_mod_cast one_le_abs hc
    nlinarith[sq_abs (c:ℝ)]
   have S:((m+5:ℕ):ℝ)≤((m+5:ℕ):ℝ)*√((m+5:ℕ):ℝ) :=le_mul_of_one_le_right (by positivity)
     (one_le_sqrt.mpr (by exact_mod_cast (show 1≤m+5 by omega)))
   have h1:((m+5:ℕ):ℝ)/18≤((d:ℝ)*c)^2*(((m+5:ℕ):ℝ)*√((m+5:ℕ):ℝ)/18) :=
    (dlR S (by norm_num)).trans (le_mul_of_one_le_left (by positivity) aa)
   have h2:qW (zi (m+5)) ((fun z:E2=>z i)∘O)≤K_*P :=X.trans (mlL U (by linarith[N.1]))
   linarith[h1,h2,V]
 rw[div_le_iff₀ (by positivity)]
 by_cases hp:p≠0
 · exact f 1 p (-q) hp (fun x=>by simpa[d,qa,zsmul_eq_mul] using cAg (· 1) (g x))
    (fun x=>by simpa[d,qa,zsmul_eq_mul] using cAg (· 1) (k x))
    ((le_max_right _ _).trans (by linarith))
 · have hr:r≠0:=fun hr=>by rw[not_not.mp hp,hr] at hd;simp at hd
   exact f 0 (-r) s (neg_ne_zero.mpr hr) (fun x=>by simpa[d,qa,zsmul_eq_mul] using cAg (· 0) (g x))
    (fun x=>by simpa[d,qa,zsmul_eq_mul] using cAg (· 0) (k x))
    ((le_max_left _ _).trans (by linarith))
private lemma je (c : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) (a : ∀ v, c v v = 0) (u v : E2) :
 c u v=(u 0*v 1-u 1*v 0)*c (e2 1 0) (e2 0 1):=by
 have b:c (e2 0 1) (e2 1 0)=-c (e2 1 0) (e2 0 1):=by
  have h:=a (e2 1 0+e2 0 1);simp only[map_add,lAA,a,zero_add,add_zero] at h;linarith
 have hu:u=u 0•e2 1 0+u 1•e2 0 1:=qf (by simp) (by simp)
 have f:v=v 0•e2 1 0+v 1•e2 0 1:=qf (by simp) (by simp)
 conv_lhs=>rw[hu,f]
 simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,a,b];ring
private lemma jl {u v : E2} (h : u 0 * v 1 - u 1 * v 0 = 0) :
 ∃ a b:ℝ,(a≠0∨b≠0)∧a•u+b•v=0:=by
 by_cases hu0:u 0=0
 · by_cases hu1:u 1=0
   · have hu:u=0:=qf (by simpa using hu0) (by simpa using hu1)
     exact⟨1,0,inl one_ne_zero,by simp[hu]⟩
   · have c:v 0=0 :=(mul_eq_zero.mp (show u 1*v 0=0 by rw[hu0] at h;linarith)).resolve_left hu1
     exact⟨v 1,-(u 1),inr (neg_ne_zero.mpr hu1),qf (by simp[hu0,c]) (by simp;ring)⟩
 · exact⟨v 0,-(u 0),inr (neg_ne_zero.mpr hu0),qf (by simp;ring) (by simp;linarith)⟩
private lemma ji {S : Type} [TpS S] [ChS E2 S] (g : qB S) (p : S) {u v : TSp I2 p}
 (hu : g.inner p u u = 1) (s : g.inner p v v = 1) (k : g.inner p u v = 0)
 (w : TSp I2 p) :
 w=g.inner p w u•u+g.inner p w v•v:=by
 have q:g.inner p v u=0:=(g.symm p v u).trans k;let f:E2:=u;let c:E2:=v;let l:E2:=w
 have hd:f 0*c 1-f 1*c 0≠0:=fun y=>by
  obtain⟨b,a,r,m⟩:=jl y;have x:b•u+a•v=0:=m;have h1:=cAg (fun z=>g.inner p z u) x
  have h2:=cAg (fun z=>g.inner p z v) x
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
   hu,s,k,q,map_zero,LinearMap.zero_apply] at h1 h2
  exact r.elim (fun h=>h (by linarith)) (fun h=>h (by linarith))
 let d:=f 0*c 1-f 1*c 0;let b:=(l 0*c 1-l 1*c 0)/d;let a:=(f 0*l 1-f 1*l 0)/d
 have n:w=b•u+a•v :=(show l=b•f+a•c from qf (by
    change l 0=b*f 0+a*c 0
    dsimp only[b,a];rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,
     eq_div_iff hd];dsimp only[d];ring)
   (by
    change l 1=b*f 1+a*c 1
    dsimp only[b,a];rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,
     eq_div_iff hd];dsimp only[d];ring))
 have ha:g.inner p w u=b:=by rw[n];simp[hu,q]
 have hb:g.inner p w v=a:=by rw[n];simp[k,s]
 rwa[ha,hb]
private lemma jw {S : Type} [TpS S] [ChS E2 S] {ori : vb S}
 {a b : Dif I2 I2 S S ∞} (h₁ : zO ori a) (h₂ : zO ori b) :
 zO ori (a.trans b):=fun p u v c=>by
 have g:=mfderiv_comp p (b.mdifferentiable qe (a p)) (a.mdifferentiable qe p)
 have f:∀ w,mfderiv I2 I2 (a.trans b) p w =
  mfderiv I2 I2 b (a p) (mfderiv I2 I2 a p w) :=
  fun w=>cAg (fun T=>T w) g
 change 0<ori.form (b (a p)) _ _;rw[f u,f v];exact h₂ (a p) _ _ (h₁ p u v c)
private lemma jQ {S : Type} [TpS S] [ChS E2 S] {ori : vb S}
 {φ : Dif I2 I2 S S ∞} (h : zO ori φ) : zO ori φ.symm := by
 intro q u' v' N;let p:=φ.symm q;have c:φ p=q:=φ.right_inv q
 let m:∀{a b:S},a=b→TSp I2 a→TSp I2 b :=fun he z=>Eq.rec z he
 have P:∀{a b:S} (he:a=b) (k g:TSp I2 a),
  ori.form a k g=ori.form b (m he k) (m he g):=by rintro _ _ rfl _ _;rfl
 let u:=mfderiv I2 I2 φ.symm q u';let v:=mfderiv I2 I2 φ.symm q v'
 have l:∀ B:TSp I2 q,m c (mfderiv I2 I2 φ p (mfderiv I2 I2 φ.symm q B))=B:=fun B=>by
  have Q:=mfderiv_comp q (φ.mdifferentiable qe p) (φ.symm.mdifferentiable qe q);let f':S→S:=φ∘φ.symm
  have ac:f'=id:=funext φ.right_inv;have h1:mfderiv I2 I2 f' q B =
   mfderiv I2 I2 φ p (mfderiv I2 I2 φ.symm q B):=cAg (fun T=>T B) Q
  have h2:∀{Y X:S→S} (hg:Y=X) (he:Y q=X q),m he (mfderiv I2 I2 Y q B)=mfderiv I2 I2 X q B:=by
   rintro _ _ rfl _;rfl
  have h3:mfderiv I2 I2 (id:S→S) q B=B:=by rw[mfderiv_id];rfl
  exact(cAg (m c) h1.symm).trans ((h2 ac c).trans h3)
 have r:∀(x:S) (a b:TSp I2 x),ori.form x b a=-ori.form x a b :=
  fun x a b=>by
   have ha:=ori.alt x (a+b);simp only[map_add,lAA,ori.alt,zero_add,add_zero] at ha;linarith
 rcases lt_trichotomy (ori.form p u v) 0 with hlt | heq | hgt
 · have aa:=h p v u (by rw[r];linarith);rw[P c,l v',l u',r] at aa;linarith
 · exfalso
   obtain⟨F,E,hw⟩:=ori.nonvanishing p;let V:E2:=F;let U:E2:=E
   have ad:ori.form p F E=(V 0*U 1-V 1*U 0) *
    ori.form p (e2 1 0) (e2 0 1):=je (ori.form p) (ori.alt p) V U
   have ae:ori.form p (e2 1 0) (e2 0 1)≠0:=fun h0=>hw (by rw[ad,h0,mul_zero])
   let ue:E2:=u;let ve:E2:=v;have af:ue 0*ve 1-ue 1*ve 0=0 :=
    (mul_eq_zero.mp ((je (ori.form p) (ori.alt p) ue ve).symm.trans heq)).resolve_right ae
   obtain⟨a,b,ag,ab⟩:∃ a b:ℝ,(a≠0∨b≠0)∧a•u+b•v=0 :=jl af;let f:=mfderiv I2 I2 φ p
   have n:∀{x y:S} (he:x=y) (M G:ℝ) (k g:TSp I2 x),m he (M•k+G•g)=M•m he k+G•m he g:=by
    rintro _ _ rfl _ _ _ _;rfl
   have O:∀{x y:S} (he:x=y),m he (0:TSp I2 x)=0:=by rintro _ _ rfl;rfl
   have s:a•u'+b•v'=0:=by
    have h1:m c (f (a•u+b•v))=0 :=(cAg (m c) ((cAg f ab).trans f.map_zero)).trans (O c)
    have h2:m c (f (a•u+b•v))=a•u'+b•v' :=(cAg (m c) ((f.map_add _ _).trans
      (cA2 (· + ·) (f.map_smul a u) (f.map_smul b v)))).trans
      ((n c a b (f u) (f v)).trans (by rw[l u',l v']))
    exact h2.symm.trans h1
   rcases ag with ha | hb
   · have hc:=cAg (fun z=>ori.form q z v') s
     simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
      ori.alt,map_zero,LinearMap.zero_apply,mul_zero,add_zero] at hc
     exact ha ((mul_eq_zero.mp hc).resolve_right N.ne')
   · have hc:=cAg (fun z=>ori.form q u' z) s
     simp only[map_add,map_smul,smul_eq_mul,ori.alt,map_zero,mul_zero,zero_add] at hc
     exact hb ((mul_eq_zero.mp hc).resolve_right N.ne')
 · exact hgt
private lemma wL {S : Type} [TpS S] [ChS E2 S] {k h : Dif I2 I2 S S ∞} (h₁ : x0 k) (h₂ : x0 h) :
 x0 (k.trans h):=by
 obtain⟨n,g,f,c⟩:=h₁;obtain⟨m,l,b,a⟩:=h₂
 exact⟨fun t=>(n t).trans (m t),l.comp (contMDiff_fst.prodMk g),
  by ext x;simp[f,b],by ext x;simp[c,a]⟩
private lemma wU {S : Type} [TpS S] [ChS E2 S]
 [IsManifold I2 ∞ S] {φ : Dif I2 I2 S S ∞} (h : x0 φ) :
 x0 φ.symm:=by
 obtain⟨H,hH,h0,h1⟩:=h;refine⟨fun t=>(H t).symm,fun⟨g,f⟩=>?_,by ext x;simp[h0],by ext x;simp[h1]⟩
 let p:=(H g).symm f;have av:H g p=f:=(H g).right_inv f;let a:=chartAt E2 p;let c:=chartAt E2 f
 have k:=mCS E2 p;have l:=mCS E2 f;let b:=a p;let E:=c f
 have G:H g (a.symm b)=f:=by simp only[b,a.left_inv k,av]
 have a1:=cMx (sMA (I:=I2) (n:=∞) (cMA E2 p)) k;have ah:=cMx (sMA (I:=I2) (n:=∞) (cMA E2 f)) l
 have ai:=cSM (sMA (I:=I2) (n:=∞) (cMA E2 p)) (a.map_source k)
 have ag:=cSM (sMA (I:=I2) (n:=∞) (cMA E2 f)) (c.map_source l)
 let Ψ:ℝ×E2→ℝ×E2:=fun z=>(z.1,c (H z.1 (a.symm z.2)))
 have Y:Ψ (g,b)=(g,E):=pEx rfl (by dsimp only[Ψ,E];rw[G])
 have ab:ContMDiffAt I2 I2 ∞ c (H g (a.symm b)) :=
  cMx (sMA (I:=I2) (n:=∞) (cMA E2 f)) (G.symm▸l)
 have V:ContDiffAt ℝ ∞ (fun z:ℝ×E2=>c (H z.1 (a.symm z.2))) (g,b):=by
  have h1:ContMDiffAt (I1.prod I2) (I1.prod I2) ∞ (fun z:ℝ×E2=>(z.1,a.symm z.2)) (g,b) :=
   contMDiffAt_fst.prodMk (ai.comp (g,b) contMDiffAt_snd)
  have h2:ContMDiffAt (I1.prod I2) I2 ∞ (fun z:ℝ×E2=>H z.1 (a.symm z.2)) (g,b) :=
   (hH.contMDiffAt (x:=(g,a.symm b))).comp (g,b) h1
  have hr:=(contMDiffAt_iff.mp (ab.comp (g,b) h2)).2
  have au:Set.range (I1.prod I2)=Set.univ:=by simp
  rw[au,contDiffWithinAt_univ] at hr;exact hr
 have s:ContDiffAt ℝ ∞ Ψ (g,b):=contDiffAt_fst.prodMk V;let F:E2→E2:=fun x=>c (H g (a.symm x))
 let m:E2→E2:=fun y=>a ((H g).symm (c.symm y))
 have X:ContDiffAt ℝ ∞ F b:=V.comp b (contDiffAt_const.prodMk contDiffAt_id)
 have aa:(H g).symm (c.symm E)=p:=by simp only[E,c.left_inv l];rfl
 have ac:ContMDiffAt I2 I2 ∞ a ((H g).symm (c.symm E)) :=
  cMx (sMA (I:=I2) (n:=∞) (cMA E2 p)) (aa.symm▸k)
 have Q:ContDiffAt ℝ ∞ m E:=contMDiffAt_iff_contDiffAt.mp
  (ac.comp E ((H g).symm.contMDiff.contMDiffAt.comp E ag))
 have ay:(fderiv ℝ m E).comp (fderiv ℝ F b)=cId ℝ E2:=by
  have ae:m∘F =ᶠ[𝓝 b] fun x=>x:=by
   filter_upwards[a.open_target.mem_nhds (a.map_source k),
    (((H g).continuous.continuousAt (x:=a.symm b)).comp
     (a.continuousOn_symm.continuousAt (a.open_target.mem_nhds (a.map_source k)))).preimage_mem_nhds
     (c.open_source.mem_nhds (by change H g (a.symm b)∈c.source;rwa[G]))] with x hx an
   change H g (a.symm x)∈c.source at an
   dsimp only[comp_apply,m,F];rw[c.left_inv an,(H g).symm_apply_apply,a.right_inv hx]
  have aq:F b=E:=by dsimp only[F,E];rw[G]
  rw[←aq,←fderiv_comp b (aq.symm▸Q.differentiableAt qe)
   (X.differentiableAt qe),ae.fderiv_eq,fderiv_fun_id]
 have az:(fderiv ℝ F b).comp (fderiv ℝ m E)=cId ℝ E2:=by
  have ae:F∘m =ᶠ[𝓝 E] fun y=>y:=by
   filter_upwards[c.open_target.mem_nhds (c.map_source l),
    (((H g).symm.continuous.continuousAt (x:=c.symm E)).comp
     (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source l)))).preimage_mem_nhds
     (a.open_source.mem_nhds (by change (H g).symm (c.symm E)∈a.source;rwa[aa]))] with y hy am
   change (H g).symm (c.symm y)∈a.source at am
   dsimp only[comp_apply,F,m];rw[a.left_inv am,(H g).apply_symm_apply,c.right_inv hy]
  have ap:m E=b:=by dsimp only[m,b];rw[aa]
  rw[←ap,←fderiv_comp E (ap.symm▸X.differentiableAt qe)
   (Q.differentiableAt qe),ae.fderiv_eq,fderiv_fun_id]
 set A:=fderiv ℝ F b;set B:=fderiv ℝ m E;set L:=fderiv ℝ Ψ (g,b)
 have ad:=(s.differentiableAt qe).hasFDerivAt
 have af:∀ v,(L v).1=v.1:=fun v =>dFL (ad.fst.unique hasFDerivAt_fst) v
 have aw:∀ w,(L (0,w)).2=A w:=fun w=>dFL
  ((ad.snd.comp b ((hasFDerivAt_const g b).prodMk (hasFDerivAt_id b))).unique
   (X.differentiableAt qe).hasFDerivAt) w
 have al:∀ v:ℝ×E2,(L v).2=v.1•(L (1,0)).2+A v.2:=fun v=>by
  have hv:v=v.1•((1:ℝ),(0:E2))+(0,v.2):=pEx (by simp) (by simp)
  calc (L v).2=(L (v.1•((1:ℝ),(0:E2))+(0,v.2))).2:=by rw[←hv]
   _=v.1•(L (1,0)).2+A v.2:=by rw[map_add,map_smul,Prod.snd_add,Prod.smul_snd,aw]
 let Le:(ℝ×E2) ≃L[ℝ] (ℝ×E2):=ContinuousLinearEquiv.equivOfInverse L
  ((ContinuousLinearMap.fst ℝ ℝ E2).prod (B.comp ((ContinuousLinearMap.snd ℝ ℝ E2) -
   (ContinuousLinearMap.fst ℝ ℝ E2).smulRight (L (1,0)).2)))
  (fun v=>pEx (af v) (by
   have:=dFL ay v.2;simp only[coe_comp,comp_apply,id_apply] at this
   change B ((L v).2-(L v).1•(L (1,0)).2)=v.2;rw[af,al,add_sub_cancel_left];exact this))
  (fun w=>pEx (af _) (by
   have:=dFL az (w.2-w.1•(L (1,0)).2);simp only[coe_comp,comp_apply,id_apply] at this
   change (L (w.1,B (w.2-w.1•(L (1,0)).2))).2=w.2;rw[al,this,add_sub_cancel]))
 have M:HasFDerivAt Ψ (Le:ℝ×E2 →L[ℝ] ℝ×E2) (g,b):=ad;let r:=s.toOpenPartialHomeomorph Ψ M qe
 have ar:(g,b)∈r.source:=s.mem_toOpenPartialHomeomorph_source M qe
 have aj:(g,E)∈r.target:=Y▸s.image_mem_toOpenPartialHomeomorph_target M qe
 have U:r.symm (g,E)=(g,b):=Y▸r.left_inv ar
 have P:ContDiffAt ℝ ∞ r.symm (g,E) :=Y▸s.to_localInverse M qe
 have O:ContMDiffAt (I1.prod I2) I2 ∞ (fun w=>(r.symm w).2) (g,E) :=
  contMDiffAt_iff.mpr ⟨P.snd.continuousAt,P.snd.contDiffWithinAt⟩
 refine((cSM (sMA (I:=I2) (n:=∞)
  (cMA E2 p)) (by change (r.symm (g,E)).2∈_;rw[U];exact a.map_source k)).comp (g,f)
  (O.comp (g,f) (contMDiffAt_fst.prodMk (ah.comp (g,f) contMDiffAt_snd)))).congr_of_eventuallyEq ?_
 have ak:ContinuousAt (fun q:ℝ×S=>(q.1,c q.2)) (g,f) :=
  cAF.prodMk ((c.continuousAt l).comp cAS)
 have N:∀ᶠ z:ℝ×E2 in 𝓝 (g,b),z.2∈a.target∧H z.1 (a.symm z.2)∈c.source :=
  inter_mem (cAS.preimage_mem_nhds (a.open_target.mem_nhds (a.map_source k)))
   ((cAt (g:=fun w:ℝ×S=>H w.1 w.2) (f:=fun z:ℝ×E2=>(z.1,a.symm z.2))
    hH.continuous.continuousAt (cAF.prodMk (cAt (f:=Prod.snd)
     (a.continuousAt_symm (a.map_source k)) cAS))).preimage_mem_nhds
    (c.open_source.mem_nhds (by
     change H g (a.symm b)∈c.source;rwa[G])))
 filter_upwards[cAS.preimage_mem_nhds (c.open_source.mem_nhds l),
  ak.preimage_mem_nhds (r.open_target.mem_nhds aj),
  ak.preimage_mem_nhds ((r.continuousAt_symm aj).preimage_mem_nhds (U.symm▸N))]
  with q hq2 hqt ⟨_,ax⟩
 have hr:Ψ (r.symm (q.1,c q.2))=(q.1,c q.2):=r.right_inv hqt
 have ao:(r.symm (q.1,c q.2)).1=q.1:=cAg Prod.fst hr
 have ax':H (r.symm (q.1,c q.2)).1 (a.symm (r.symm (q.1,c q.2)).2)∈c.source:=ax
 have h2:c (H (r.symm (q.1,c q.2)).1 (a.symm (r.symm (q.1,c q.2)).2))=c q.2:=cAg Prod.snd hr
 rw[ao] at ax' h2;have a0:=c.injOn ax' hq2 h2
 exact(H q.1).injective (((H q.1).right_inv q.2).trans a0.symm)
private lemma jv {S : Type} [TpS S] [ChS E2 S]
 {f c : qB S} {φ : Dif I2 I2 S S ∞} {K_ : ℝ} (h : kN f c φ K_)
 (p : S) {u v : TSp I2 p} (hu : f.inner p u u = 1) (hv : f.inner p v v = 1)
 (s : f.inner p u v = 0) (w : TSp I2 p) :
 let L:=mfderiv I2 I2 φ p
 c.inner (φ p) (L w) (L w)≤K_ *√(c.inner (φ p) (L u) (L u)*c.inner (φ p) (L v) (L v) -
   c.inner (φ p) (L u) (L v)^2)*f.inner p w w:=by
 intro L;let a:=f.inner p w u;let b:=f.inner p w v;have Q:f.inner p v u=0:=(f.symm p v u).trans s
 have hw:w=a•u+b•v:=ji f p hu hv s w;have F:f.inner p w w=a^2+b^2:=by
  conv_lhs=>rw[hw]
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,hu,hv,s,Q];ring
 by_cases hr0:a^2+b^2=0
 · have aa:a=0:=sq_eq_zero_iff.mp (le_antisymm (by linarith[sqN b]) (sqN a))
   have Y:b=0:=sq_eq_zero_iff.mp (le_antisymm (by linarith[sqN a]) (sqN b))
   have V:w=0:=by rw[hw,aa,Y,zero_smul,zero_smul,add_zero]
   simp[V]
 · have U:0<a^2+b^2:=lLN (by positivity) (nSy hr0)
   let r:=√(a^2+b^2);have k:0 < r:=sqrt_pos.mpr U;have X:r^2=a^2+b^2:=sq_sqrt U.le
   let g:=(a/r)•u+(b/r)•v;let l:=(-b/r)•u+(a/r)•v
   have q:∀ n m y x:ℝ,f.inner p (n•u+m•v) (y•u+x•v) =n*y+m*x:=fun n m y x=>by
    simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,hu,hv,s,Q];ring
   have E:f.inner p g g=1 :=(q _ _ _ _).trans (by field_simp[k.ne'];linarith)
   have z:f.inner p l l=1 :=(q _ _ _ _).trans (by field_simp[k.ne'];linarith)
   have O:f.inner p g l=0 :=(q _ _ _ _).trans (by field_simp[k.ne'];ring);have hq:=h.2 p g l E z O
   have G:c.inner (φ p) (L g) (L g)*c.inner (φ p) (L l) (L l) - c.inner (φ p) (L g) (L l)^2 =
    c.inner (φ p) (L u) (L u)*c.inner (φ p) (L v) (L v) -
    c.inner (φ p) (L u) (L v)^2:=by
    have M:∀ n m y x:ℝ,c.inner (φ p) (L (n•u+m•v)) (L (y•u+x•v)) =n*y*c.inner (φ p) (L u) (L u) +
     (n*x+m*y)*c.inner (φ p) (L u) (L v) +
     m*x*c.inner (φ p) (L v) (L v):=fun n m y x=>by
     rw[L.map_add,L.map_add,L.map_smul,L.map_smul,L.map_smul,L.map_smul]
     simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
      c.symm (φ p) (L v) (L u)];ring
    dsimp only[g,l];rw[M,M,M];set A:=c.inner (φ p) (L u) (L u);set B:=c.inner (φ p) (L v) (L v)
    set C:=c.inner (φ p) (L u) (L v)
    have P:(a/r)*(a/r)-(b/r)*(-b/r)=1:=by field_simp[k.ne'];linarith
    calc _=(A*B-C ^ 2)*((a/r)*(a/r)-(b/r)*(-b/r))^2:=by ring
     _=A*B-C ^ 2:=by rw[P,one_pow,mul_one]
   have N:L w=r•L g:=by
    have h1:w=r•g:=by
     rw[hw];dsimp[g];rw[smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ k.ne',mul_div_cancel₀ _ k.ne']
    rw[h1,L.map_smul]
   rw[G] at hq;rw[N,F,←X];simp only[map_smul,lSA,smul_eq_mul];have:=mlR hq (sqN r);linarith
private lemma w8 {S : Type} [TpS S] [ChS E2 S] (g : qB S) (p : S) : ∃ u v:TSp I2 p,
  g.inner p u u=1∧g.inner p v v=1∧g.inner p u v=0:=by
 let a:TSp I2 p:=e2 1 0;let b:TSp I2 p:=e2 0 1
 have f:a≠0:=fun h=>one_ne_zero ((wc 1 0).symm.trans (cAg (fun z:E2=>z 0) (show e2 1 0=0 from h)))
 have hE:0<g.inner p a a:=g.pos p a f;let r:=√(g.inner p a a);have m:0 < r:=sqrt_pos.mpr hE
 have x:r^2=g.inner p a a:=sq_sqrt hE.le;let u:TSp I2 p:=r⁻¹•a;have hu:g.inner p u u=1:=by
  simp only[u,map_smul,lSA,smul_eq_mul];field_simp[m.ne'];linarith
 let w:TSp I2 p:=b-g.inner p b u•u
 have k:g.inner p u w=0:=by simp only[w,map_sub,map_smul,smul_eq_mul,hu,g.symm p b u];ring
 have c:w≠0:=fun y=>by
  have h1:=cAg (fun z:E2=>z 1) (show(e2 0 1-g.inner p b u•(r⁻¹•e2 1 0))=0 from y);simp at h1
 have n:0<g.inner p w w:=g.pos p w c;let s:=√(g.inner p w w);have l:0<s:=sqrt_pos.mpr n
 have q:s^2=g.inner p w w:=sq_sqrt n.le;refine⟨u,s⁻¹•w,hu,?_,?_⟩
 · simp only[map_smul,lSA,smul_eq_mul];field_simp[l.ne'];linarith
 · simp only[map_smul,smul_eq_mul,k,mul_zero]
private lemma wB {S : Type} [TpS S] [ChS E2 S] {r b g₃ : qB S} {l a : Dif I2 I2 S S ∞} {E B : ℝ}
 (h₁ : kN r b l E) (h₂ : kN b g₃ a B) :
 kN r g₃ (l.trans a) (E*B):=by
 refine⟨one_le_mul_of_one_le_of_one_le h₁.1 h₂.1,fun p u v hu X F=>?_⟩
 let q:=l p;let f:=mfderiv I2 I2 l p;let c:=mfderiv I2 I2 a q
 have V:∀ w,mfderiv I2 I2 (l.trans a) p w=c (f w) :=
  dFL (mfderiv_comp p (a.mdifferentiable qe q) (l.mdifferentiable qe p))
 change g₃.inner (a q) _ _≤E*B*√(_*_-_^2);rw[V u,V v];obtain⟨n,m,x,s,k⟩:=w8 b q
 have hd:=ji b q x s k;let U:=b.inner q (f u) n;let Q:=b.inner q (f u) m
 let P:=b.inner q (f v) n;let O:=b.inner q (f v) m
 have M:b.inner q (f u) (f u)*b.inner q (f v) (f v)-b.inner q (f u) (f v)^2 =(U*O-Q*P)^2:=by
  conv_lhs=>rw[hd (f u),hd (f v)]
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
   x,s,k,(b.symm q m n).trans k,U,Q,P,O];ring
 have N:∀ h g z y:ℝ,g₃.inner (a q) (c (h•n+g•m)) (c (z•n+y•m)) =
  h*z*g₃.inner (a q) (c n) (c n)+(h*y+g*z)*g₃.inner (a q) (c n) (c m) +
  g*y*g₃.inner (a q) (c m) (c m):=fun h g z y=>by
  simp only[map_add,map_smul,lAA,lSA,smul_eq_mul,
   g₃.symm (a q) (c m) (c n)];ring
 have G:g₃.inner (a q) (c (f u)) (c (f u))*g₃.inner (a q) (c (f v)) (c (f v)) -
  g₃.inner (a q) (c (f u)) (c (f v))^2=(U*O-Q*P)^2 *
  (g₃.inner (a q) (c n) (c n)*g₃.inner (a q) (c m) (c m) - g₃.inner (a q) (c n) (c m)^2):=by
  conv_lhs=>rw[hd (f u),hd (f v)]
  rw[N,N,N];ring
 change _≤E*B*√(g₃.inner (a q) (c (f u)) (c (f u))*g₃.inner (a q) (c (f v)) (c (f v))-g₃.inner (a q)
  (c (f u)) (c (f v))^2)
 rw[G,sqrt_mul (sqN _),←M]
 exact(jv h₂ q x s k (f u)).trans ((mlL (h₁.2 p u v hu X F)
   (mlN (by linarith[h₂.1]) (srN _))).trans_eq (by ring))
private lemma vz {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] (ori : vb S) :
 (∀ g:qB S,ze ori g g=0) ∧
 (∀ g₁ g₂:qB S,0≤ze ori g₁ g₂) ∧
 (∀ g₁ g₂:qB S,ze ori g₁ g₂=ze ori g₂ g₁) ∧
 (∀ g₁ g₂ g₃:qB S,ze ori g₁ g₃≤ze ori g₁ g₂+ze ori g₂ g₃):=by
 have q:∀ g:qB S,ze ori g g=0:=fun g =>
  le_antisymm (by
   simpa using xx ori (zk ori) xI (zH (g₁:=g) (g₂:=g) (m:=1) (M:=1) z1p le_rfl
     (fun _ _=>by simp) (fun _ _=>by simp)))
   ((zW ori g g).trans (by
    by_cases hne:Nonempty S
    · exact zy ori g g
    · unfold ze teichmullerDist zr moduliDist;exact le_of_eq (cAg _ (by
       have h1:∀(φ:Dif I2 I2 S S ∞) n,
        kN g g φ n↔1≤n:=fun _ _ =>
        ⟨fun h=>h.1,fun h=>⟨h,fun p=>(hne ⟨p⟩).elim⟩⟩
       have h2 : {r:ℝ | ∃ φ n,zO ori φ∧x0 φ∧kN g g φ n ∧r=log n}=Ici 0:=ext fun r =>
        ⟨fun⟨_,_,_,_,E,l⟩=>l▸log_nonneg E.1,fun(l:0≤r)=>⟨dRf I2 S ∞,exp r,zk ori,
          xI,(h1 _ _).mpr (one_le_exp l),(log_exp r).symm⟩⟩
       have h3 : {r:ℝ | ∃ φ n,zO ori φ∧kN g g φ n ∧r=log n}=Ici 0:=ext fun r =>
        ⟨fun⟨_,_,_,E,l⟩=>l▸log_nonneg E.1,fun(l:0≤r)=>⟨dRf I2 S ∞,exp r,zk ori,
          (h1 _ _).mpr (one_le_exp l),(log_exp r).symm⟩⟩
       rw[h2,h3]))))
 have B:∀ g₁ g₂:qB S,0≤ze ori g₁ g₂:=fun g₁ g₂ =>
  mlN (by norm_num) (sInf_nonneg fun _ ⟨_,_,_,_,E,l⟩ =>l▸log_nonneg E.1)
 have c:∀ g₁ g₂:qB S,ze ori g₂ g₁≤ze ori g₁ g₂:=fun g₁ g₂=>by
  by_cases hne:Nonempty S
  · exact mlL (le_csInf (q6 ori g₁ g₂) fun _ ⟨φ,n,Q,N,P,l⟩=>l▸csInf_le ⟨0,fun _ ⟨_,_,_,_,E,he⟩ =>
      he▸log_nonneg E.1⟩
      ⟨φ.symm,n,jQ Q,wU N,kv P,rfl⟩) (by norm_num)
  · have F:∀ a b:qB S,ze ori a b=0:=fun a b =>
     le_antisymm (by
      simpa using(xx ori (zk ori) xI
      ⟨le_rfl,fun p=>(hne ⟨p⟩).elim⟩)) (B a b)
    rw[F,F]
 have G:∀ g₁ g₂ g₃:qB S,ze ori g₁ g₃≤ze ori g₁ g₂+ze ori g₂ g₃ :=
  fun g₁ g₂ g₃=>by
   by_cases hne:Nonempty S
   · refine lAd fun ε hε=>?_
     obtain⟨aa,⟨φ1,K1,V,z,k,x⟩,O⟩ :=eLC (q6 ori g₁ g₂)
       (show sInf _<2*ze ori g₁ g₂+ε by unfold ze teichmullerDist;linarith)
     obtain⟨Y,⟨φ2,K2,U,y,f,s⟩,hlt2⟩ :=eLC (q6 ori g₂ g₃)
       (show sInf _<2*ze ori g₂ g₃+ε by unfold ze teichmullerDist;linarith)
     have X:=xx ori (jw V U) (wL z y) (wB k f)
     rw[log_mul (by linarith[k.1]) (by linarith[f.1]),←x,←s] at X;linarith
   · have F:∀ a b:qB S,ze ori a b=0:=fun a b =>
      le_antisymm (by
       simpa using(xx ori (zk ori) xI
       ⟨le_rfl,fun p=>(hne ⟨p⟩).elim⟩)) (B a b)
     rw[F,F,F,add_zero]
 exact⟨q,B,fun g₁ g₂=>le_antisymm (c g₂ g₁) (c g₁ g₂),G⟩
private lemma j5 {S : Type} [TpS S] [CpS S] [ChS E2 S] [IsManifold I2 ∞ S] (ori : vb S) :
 (∀ g:qB S,zr ori g g=0) ∧
 (∀ g₁ g₂:qB S,0≤zr ori g₁ g₂) ∧
 (∀ g₁ g₂:qB S,zr ori g₁ g₂=zr ori g₂ g₁) ∧
 (∀ g₁ g₂ g₃:qB S,zr ori g₁ g₃≤zr ori g₁ g₂+zr ori g₂ g₃):=by
 have k:∀ g:qB S,zr ori g g=0:=fun g =>
  le_antisymm (by
   simpa using vK ori (zk ori) (zH (g₁:=g) (g₂:=g) (m:=1) (M:=1) z1p le_rfl
     (fun _ _=>by simp) (fun _ _=>by simp)))
   (zW ori g g)
 have c:∀ g₁ g₂:qB S,zr ori g₂ g₁≤zr ori g₁ g₂:=fun g₁ g₂=>by
  by_cases hne:Nonempty S
  · exact mlL (le_csInf (xH ori g₁ g₂) fun _ ⟨φ,V,y,x,Q⟩=>Q▸csInf_le ⟨0,fun _ ⟨_,_,_,U,he⟩ =>
      he▸log_nonneg U.1⟩
      ⟨φ.symm,V,jQ y,kv x,rfl⟩) (by norm_num)
  · have q:∀ a b:qB S,zr ori a b=0:=fun a b =>
     le_antisymm (by
      simpa using(vK ori (zk ori)
      ⟨le_rfl,fun p=>(hne ⟨p⟩).elim⟩)) (zW ori a b)
    rw[q,q]
 have r:∀ g₁ g₂ g₃:qB S,zr ori g₁ g₃≤zr ori g₁ g₂+zr ori g₂ g₃ :=
  fun g₁ g₂ g₃=>by
   by_cases hne:Nonempty S
   · refine lAd fun N hε=>?_
     obtain⟨G,⟨P,K1,B,h,n⟩,s⟩ :=eLC (xH ori g₁ g₂)
       (show sInf _<2*zr ori g₁ g₂+N by unfold zr moduliDist;linarith)
     obtain⟨F,⟨O,K2,z,f,l⟩,hlt2⟩ :=eLC (xH ori g₂ g₃)
       (show sInf _<2*zr ori g₂ g₃+N by unfold zr moduliDist;linarith)
     have E:=vK ori (jw B z) (wB h f);rw[log_mul (by linarith[h.1]) (by linarith[f.1]),←n,←l] at E
     linarith
   · have q:∀ a b:qB S,zr ori a b=0:=fun a b =>
      le_antisymm (by
       simpa using(vK ori (zk ori)
       ⟨le_rfl,fun p=>(hne ⟨p⟩).elim⟩)) (zW ori a b)
     rw[q,q,q,add_zero]
 exact⟨k,zW ori,fun g₁ g₂=>le_antisymm (c g₂ g₁) (c g₁ g₂),r⟩
private lemma vr {τ₁ τ₂ : K} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
 1≤z6 τ₁ τ₂:=by
 unfold z6 hyperbolicArg;rw[one_le_div (by positivity)]
 nlinarith[sqN (τ₁.re - τ₂.re),sqN (τ₁.im - τ₂.im)]
private lemma x4 {τ₁ τ₂ : K} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
 0≤xJ τ₁ τ₂ :=
 log_nonneg (by linarith[vr h₁ h₂,srN (z6 τ₁ τ₂^2-1)])
private lemma jC {τ₁ τ₂ : K} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
 exp (xJ τ₁ τ₂)=z6 τ₁ τ₂+√(z6 τ₁ τ₂^2-1) :=
 exp_log (by linarith[vr h₁ h₂,srN (z6 τ₁ τ₂^2-1)])
private lemma wI (s : ℝ) : (I / (s : K)).re = 0 := by
 rw[Complex.div_ofReal_re,Complex.I_re,zero_div]
private lemma wi (s : ℝ) : (I / (s : K)).im = s⁻¹ := by
 rw[Complex.div_ofReal_im,Complex.I_im,one_div]
private lemma jf {s : ℝ} (a : 1 ≤ s) : 0 < (I / (s : K)).im := by
 rw[wi];exact inv_pos.mpr (lLe z1p a)
private lemma v8 {a : ℝ} (c : 1 ≤ a) :
 xJ (I/(a:K)) I=log a:=by
 have b:0<a:=by linarith
 have g:(I/(a:K)).re=0:=wI a;have k:(I/(a:K)).im=a⁻¹:=wi a;have l:z6 (I/(a:K)) I=(a+a⁻¹)/2:=by
  unfold z6 hyperbolicArg;rw[g,k,Complex.I_re,Complex.I_im]
  rw[show((0-0)^2+a⁻¹^2+1^2)/(2*a⁻¹*1) =(a⁻¹^2+1)/(2*a⁻¹) by ring];field_simp[b.ne'];ring
 have f:((a+a⁻¹)/2)^2-1=((a-a⁻¹)/2)^2:=by field_simp[b.ne'];ring
 have h:0≤(a-a⁻¹)/2:=by have:a⁻¹≤1:=inv_le_one_of_one_le₀ c;linarith
 unfold xJ hyperbolicDist;dsimp only[z6] at l;rw[l,f,sqrt_sq h];congr 1;ring
private def qv (τ : K) (a b : ℝ) : ℝ := ((τ.re^2 + τ.im^2)*a^2-2 * τ.re*a*b+b^2) / τ.im
private lemma v3 (τ : K) (a b : ℝ) :
 qv τ (-b) a=((a+b * τ.re)^2+(b * τ.im)^2) / τ.im:=by
 unfold qv;ring
private lemma xL {τ : K} (hτ : 0 < τ.im) (a b : ℝ) : 0 ≤ qv τ a b := by
 have h:qv τ a b=qv τ (-(-a)) b:=by simp
 rw[h,v3];positivity
private def zI (g : qB qr) (a b : ℤ) : ℝ := sInf {E:ℝ | ∃ u:E2 → ℝ,ContDiff ℝ ∞ u ∧
  (∀ x,u (x+e2 1 0)=u x+a)∧(∀ x,u (x+e2 0 1)=u x+b)∧E=qW g u}
private lemma xR (g : qB qr) {a b : ℤ} {u : E2 → ℝ} (hu : ContDiff ℝ ∞ u)
 (f : ∀ x, u (x + e2 1 0) = u x + a) (c : ∀ x, u (x + e2 0 1) = u x + b) :
 zI g a b≤qW g u :=
 csInf_le ⟨0,fun _ ⟨v,_,_,_,hE⟩=>hE ▸iNn z01 fun _ _ =>iNn z01 fun _ _=>vQ g v _⟩
  ⟨u,hu,f,c,rfl⟩
private lemma kf (g : qB qr) (a b : ℤ) {B : ℝ} (h : ∀ u : E2 → ℝ, ContDiff ℝ ∞ u →
  (∀ x, u (x + e2 1 0) = u x + a) → (∀ x, u (x + e2 0 1) = u x + b) →
  B ≤ qW g u) : B ≤ zI g a b :=
 le_csInf ⟨_,fun x=>(a:ℝ)*x 0+(b:ℝ)*x 1,(cd0.mul (qc 0)).add (cd0.mul (qc 1)),
  fun x=>by simp;ring,fun x=>by simp;ring,rfl⟩
  fun _ ⟨u,hu,f,c,hE⟩=>hE▸h u hu f c
private lemma zM (τ : K) (hτ : 0 < τ.im) (x : E2) : xe (qb τ hτ) x=1∧xF (qb τ hτ) x = τ.re ∧
 x1 (qb τ hτ) x = τ.re^2 + τ.im^2 :=
 ⟨by
  change (qM 1 τ.re (τ.re^2 + τ.im^2) (e2 1 0)) (e2 1 0)=1;simp[qM],
  by change (qM 1 τ.re (τ.re^2 + τ.im^2) (e2 1 0)) (e2 0 1) = τ.re;simp[qM],
  by change (qM 1 τ.re (τ.re^2 + τ.im^2) (e2 0 1)) (e2 0 1)=_;simp[qM]⟩
private lemma z8 (τ : K) (hτ : 0 < τ.im) (u : E2 → ℝ) (x : E2) : q2 (qb τ hτ) u x =
  qv τ (fderiv ℝ u x (e2 1 0)) (fderiv ℝ u x (e2 0 1)):=by
 obtain⟨hE,b,a⟩:=zM τ hτ x;unfold q2 qv;rw[hE,b,a]
 rw[show 1*(τ.re^2 + τ.im^2) - τ.re^2=τ.im^2 by ring,sqrt_sq hτ.le,one_mul]
private lemma wH {u : E2 → ℝ} {a b : ℝ}
 (g : ∀ x, u (x + e2 1 0) = u x + a) (f : ∀ x, u (x + e2 0 1) = u x + b)
 (x : E2) (k l : ℤ) : u (x + qa k l) = u x + (k * a + l * b) := by
 have h1:∀(m:ℤ) y,u (y+qa m 0)=u y+m*a:=fun m=>by
  induction m using induction_on with
  | zero=>exact fun y=>by simp[qa,show e2 0 0=0 from qf rfl rfl]
  | succ n c =>
    intro y
    rw[show y+qa ((n:ℤ)+1) 0=(y+qa n 0)+e2 1 0 from
     qf (by simp[qa,add_assoc]) (by simp[qa]),g,c];push_cast;ring
  | pred n c =>
    intro y;have h:=g (y+qa (-(n:ℤ)-1) 0)
    rw[show y+qa (-(n:ℤ)-1) 0+e2 1 0=y+qa (-(n:ℤ)) 0 from
     qf (by simp[qa];ring) (by simp[qa]),c] at h
    push_cast at h ⊢;linarith
 have h2:∀(m:ℤ) y,u (y+qa 0 m)=u y+m*b:=fun m=>by
  induction m using induction_on with
  | zero=>exact fun y=>by simp[qa,show e2 0 0=0 from qf rfl rfl]
  | succ n c =>
    intro y
    rw[show y+qa 0 ((n:ℤ)+1)=(y+qa 0 n)+e2 0 1 from
     qf (by simp[qa]) (by simp[qa,add_assoc]),f,c];push_cast;ring
  | pred n c =>
    intro y;have h:=f (y+qa 0 (-(n:ℤ)-1))
    rw[show y+qa 0 (-(n:ℤ)-1)+e2 0 1=y+qa 0 (-(n:ℤ)) from
     qf (by simp[qa]) (by simp[qa];ring),c] at h
    push_cast at h ⊢;linarith
 rw[show x+qa k l=(x+qa k 0)+qa 0 l from qf (by simp[qa]) (by simp[qa]),h2,h1];ring
private lemma xZ (τ : K) (hτ : 0 < τ.im) (a b : ℤ) :
 zI (qb τ hτ) a b=qv τ a b:=by
 let m:E2→ℝ:=fun x=>(a:ℝ)*x 0+(b:ℝ)*x 1
 have B:ContDiff ℝ ∞ m :=(cd0.mul (qc 0)).add (cd0.mul (qc 1))
 have q:∀ x:E2,fderiv ℝ m x =(a:ℝ)•(proj (0:Fin 2):E2 →L[ℝ] ℝ) +
  (b:ℝ)•(proj (1:Fin 2):E2 →L[ℝ] ℝ):=fun x =>
  ((((proj (0:Fin 2):E2 →L[ℝ] ℝ).hasFDerivAt.const_smul (a:ℝ)).add
   ((proj (1:Fin 2):E2 →L[ℝ] ℝ).hasFDerivAt.const_smul (b:ℝ)))).fderiv
 refine le_antisymm ?_ (kf _ a b fun u hu hx Y=>?_)
 · refine(xR _ B (fun x=>by simp[m];ring) (fun x=>by simp[m];ring)).trans_eq ?_
   unfold qW;simp[z8 τ hτ,q]
 · have M:Continuous (fderiv ℝ u) :=
    (hu.of_le (by simp):ContDiff ℝ 1 u).continuous_fderiv one_ne_zero
   have s:Continuous (fun w:ℝ×ℝ=>e2 w.1 w.2) :=(qC (n:=∞) cd1 cd2).continuous
   have l:Continuous (fun w:ℝ×ℝ=>fderiv ℝ u (e2 w.1 w.2) (e2 1 0)) :=
    (cAp ℝ ℝ (e2 1 0)).continuous.comp (M.comp s)
   have k:Continuous (fun w:ℝ×ℝ=>fderiv ℝ u (e2 w.1 w.2) (e2 0 1)) :=
    (cAp ℝ ℝ (e2 0 1)).continuous.comp (M.comp s)
   have U:∀ y:ℝ,(∫ x in 0..1,fderiv ℝ u (e2 x y) (e2 1 0))=a:=fun y=>by
    rw[iFt (f:=fun x=>u (e2 x y)) (fun x _=>by
      simpa[comp_def] using ((hu.differentiable qe (e2 x y)).hasFDerivAt.comp x
        (vA x y)).hasDerivAt)
     (xY l y 0 1)]
    have h:=hx (e2 0 y);rw[show e2 0 y+e2 1 0=e2 1 y from(qf (by simp) (by simp))] at h;linarith
   have S:∀ x:ℝ,(∫ y in 0..1,fderiv ℝ u (e2 x y) (e2 0 1))=b:=fun x=>by
    rw[iFt (f:=fun y=>u (e2 x y)) (fun y _=>by
      simpa[comp_def] using ((hu.differentiable qe (e2 x y)).hasFDerivAt.comp y
        (z7 x y)).hasDerivAt)
     (yq k x 0 1)]
    have h:=Y (e2 x 0);rw[show e2 x 0+e2 0 1=e2 x 1 from(qf (by simp) (by simp))] at h;linarith
   let g:=(2*((τ.re^2 + τ.im^2)*a - τ.re*b)) / τ.im;let c:=(2*(b - τ.re*a)) / τ.im
   have O:∀ x y:ℝ,qv τ a b+g*(fderiv ℝ u (e2 x y) (e2 1 0)-a) +
    c*(fderiv ℝ u (e2 x y) (e2 0 1)-b)≤q2 (qb τ hτ) u (e2 x y) :=
    fun x y=>by
     rw[z8 τ hτ];have V:=xL hτ (fderiv ℝ u (e2 x y) (e2 1 0)-a) (fderiv ℝ u (e2 x y) (e2 0 1)-b)
     have X:qv τ (fderiv ℝ u (e2 x y) (e2 1 0)) (fderiv ℝ u (e2 x y) (e2 0 1)) -
      (qv τ a b+g*(fderiv ℝ u (e2 x y) (e2 1 0)-a) +c*(fderiv ℝ u (e2 x y) (e2 0 1)-b)) =
      qv τ (fderiv ℝ u (e2 x y) (e2 1 0)-a) (fderiv ℝ u (e2 x y) (e2 0 1)-b):=by
      dsimp only[qv,g,c];field_simp[hτ.ne'];ring
     linarith
   let N:ℝ×ℝ→ℝ:=fun w=>qv τ a b+g*(fderiv ℝ u (e2 w.1 w.2) (e2 1 0)-a) +
    c*(fderiv ℝ u (e2 w.1 w.2) (e2 0 1)-b)
   have E:Continuous N :=(cc0.add (cc0.mul (l.sub cc0))).add
     (cc0.mul (k.sub cc0))
   have Q:Continuous (fun w:ℝ×ℝ=>q2 (qb τ hτ) u (e2 w.1 w.2)) :=(zq _ hu).comp s
   have P:(∫ y in 0..1,∫ x in 0..1,N (x,y)) ≤
    qW (qb τ hτ) u:=xG E Q fun x y=>O x y
   have p:(∫ y in 0..1,∫ x in 0..1,N (x,y))=qv τ a b:=by
    have z:∀ y:ℝ,(∫ x in 0..1,N (x,y)) =
     qv τ a b+c*((∫ x in 0..1,fderiv ℝ u (e2 x y) (e2 0 1))-b):=fun y=>by
     dsimp only[N];have r:=xY l y 0 1;have G:=xY k y 0 1
     rw[integral_add (iIc.add ((r.sub iIc).const_mul g))
      ((G.sub iIc).const_mul c),
      integral_add iIc ((r.sub iIc).const_mul g),
      iCl,iCl,
      integral_sub r iIc,
      integral_sub G iIc,U y]
     simp
    simp_rw[z]
    have F:Continuous (fun y=>∫ x in 0..1,fderiv ℝ u (e2 x y) (e2 0 1)) :=cPI
      (f:=fun y x=>fderiv ℝ u (e2 x y) (e2 0 1)) (k.comp csw) 0 1
    rw[integral_add iIc
     (((F.intervalIntegrable 0 1).sub iIc).const_mul c),
     iCl,
     integral_sub (F.intervalIntegrable 0 1) iIc,
     qt k]
    simp[S]
   rwa[p] at P
private lemma jK {f c : qB qr} {φ : Dif I2 I2 qr qr ∞}
 {B : ℝ} (G : x0 φ) (z : kN f c φ B) (a b : ℤ) :
 zI c a b≤B*zI f a b:=by
 obtain⟨Φ,V,p,q,r,s,Q,M,n,h,g,m,_,_,_,F,E,_,hi⟩ :=xy φ;obtain⟨hp,hq,Y,X⟩:=hi G
 have U:0≤B:=by linarith[z.1]
 have y:∀ u:E2→ℝ,ContDiff ℝ ∞ u →(∀ x,u (x+e2 1 0)=u x+a)→(∀ x,u (x+e2 0 1)=u x+b) →
  zI c a b≤B*qW f u:=fun u hu P O=>by
  have S:=xS z Q M n h g m hu (fun k l=>⟨k*a+l*b,fun x=>wH P O x k l⟩)
  refine(xR c (hu.comp M) (fun x=>?_) (fun x=>?_)).trans S
  · dsimp only[comp_apply];rw[F x,hp,hq,Y,X];simpa[qa] using P (V x)
  · dsimp only[comp_apply];rw[E x,hp,hq,Y,X];simpa[qa] using O (V x)
 by_cases hK:B=0
 · linarith[z.1]
 · have N:0<B:=lLN U (nSy hK);rw[←div_le_iff₀' N]
   exact kf f a b fun u hu P O=>(div_le_iff₀' N).mpr (y u hu P O)
private lemma ki {c f b X : ℝ} (m : 0 < c)
 (q : c * b - f ^ 2 = 1) (x : c + b = 2 * X) (hX : 1 ≤ X) :
 (∀ k h:ℝ,c*k^2+2*f*k*h+b*h^2 ≤(X+√(X^2-1))*(k^2+h^2)) ∧
 (∃ k h:ℝ,k^2+h^2=1 ∧c*k^2+2*f*k*h+b*h^2=X+√(X^2-1)):=by
 let S:=√(X^2-1);have U:0≤S:=srN _;have O:S^2=X^2-1:=sq_sqrt (by nlinarith)
 let a:=X+S;have N:a-c=(b-c)/2+S:=by dsimp[a];linarith
 have M:a-b=(c-b)/2+S:=by dsimp[a];linarith
 have g:(a-c)*(a-b)=f^2:=by
  rw[N,M]
  have:S^2=((c-b)/2)^2+f^2:=by rw[O];linear_combination ((c+b+2*X)/4)*x.symm+q
  linarith
 have P:(a-c)+(a-b)=2*S:=by linarith
 have p:0≤a-c:=by
  by_contra V;have:0≤a-b:=by linarith
  nlinarith[sqN f]
 have n:0≤a-b:=by by_contra V;nlinarith[sqN f]
 have F:∀ k h:ℝ,c*k^2+2*f*k*h+b*h^2≤a*(k^2+h^2) :=
  fun k h=>by
   by_cases h1:a-c=0
   · have l:f=0:=sq_eq_zero_iff.mp (by rw[←g,h1,zero_mul]);have E:c=a:=by linarith
     have B:b≤a:=by linarith
     rw[l,E];linarith[mlR B (sqN h)]
   · have z:0<a-c:=lLN p (nSy h1);have G:(a-c)*(a*(k^2+h^2) - (c*k^2+2*f*k*h+b*h^2)) =
      ((a-c)*k-f*h)^2:=by linear_combination h^2*g
     exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw[G];exact sqN _) z)
 refine⟨F,?_⟩
 by_cases h2:a-b=0
 · have l:f=0:=sq_eq_zero_iff.mp (by rw[←g,h2,mul_zero])
   exact⟨0,1,by norm_num,by rw[l];linarith⟩
 · have Q:0<a-b:=lLN n (nSy h2);let r:=√((a-b)^2+f^2);have s:0 < r:=sqrt_pos.mpr (by positivity)
   have y:r^2=(a-b)^2+f^2:=sq_sqrt (by positivity)
   refine⟨(a-b)/r,f/r,by field_simp[s.ne'];linarith,?_⟩
   field_simp[s.ne'];rw[y]
   linear_combination -(a-b)*g
private lemma wb (τ₁ τ₂ : K) (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) : ∃ c g f:ℝ,0<c∧c*f-g^2=1 ∧
  c+f=2*z6 τ₁ τ₂ ∧
  ∀ a b:ℝ,qv τ₁ a b=(sqrt τ₁.im*a)^2+((b - τ₁.re*a)/sqrt τ₁.im)^2 ∧qv τ₂ a b =
    c*(sqrt τ₁.im*a)^2 +
    2*g*(sqrt τ₁.im*a)*((b - τ₁.re*a)/sqrt τ₁.im) +
    f*((b - τ₁.re*a)/sqrt τ₁.im)^2:=by
 let c:=((τ₂.re - τ₁.re)^2 + τ₂.im^2)/(τ₁.im * τ₂.im);let g:=(τ₁.re - τ₂.re) / τ₂.im
 let f:=τ₁.im / τ₂.im;have k:0<sqrt τ₁.im:=sqrt_pos.mpr h₁
 have h:sqrt τ₁.im^2=τ₁.im:=sq_sqrt h₁.le
 refine⟨c,g,f,by positivity,
  by dsimp[c,g,f];field_simp[h₁.ne',h₂.ne'];ring,
  by dsimp[c,f];unfold z6 hyperbolicArg;field_simp[h₁.ne',h₂.ne'];ring,
  fun a b=>⟨?_,?_⟩⟩
 · dsimp only[qv];rw[mul_pow,div_pow,h];field_simp[h₁.ne'];ring
 · dsimp only[qv,c,g,f]
   rw[mul_pow,div_pow,h,show 2*((τ₁.re - τ₂.re) / τ₂.im)*(sqrt τ₁.im*a) *
    ((b - τ₁.re*a)/sqrt τ₁.im) =
    2*((τ₁.re - τ₂.re) / τ₂.im)*a*(b - τ₁.re*a) by field_simp[k.ne']]
   field_simp[h₁.ne',h₂.ne'];ring
private lemma kg {τ₁ τ₂ : K} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (p : ℝ) :
 (∀ a b:ℤ,qv τ₂ a b≤p*qv τ₁ a b)↔exp (xJ τ₁ τ₂)≤p:=by
 obtain⟨m11,m12,m22,ad,B,X,m⟩:=wb τ₁ τ₂ h₁ h₂;obtain⟨ae,⟨x,E,r,heq⟩⟩ :=ki ad B X (vr h₁ h₂)
 rw[jC h₁ h₂];refine⟨fun q=>?_,fun hK a b=>?_⟩
 · let y:=sqrt τ₁.im;have O:0<y:=sqrt_pos.mpr h₁;have hs1:y^2=τ₁.im:=sq_sqrt h₁.le;let c:=x/y
   let f:=τ₁.re*c+y*E;have G:y*c=x:=mul_div_cancel₀ x O.ne'
   have F:(f - τ₁.re*c)/y=E:=by dsimp[f];rw[add_sub_cancel_left,mul_div_cancel_left₀ _ O.ne']
   have ag:qv τ₁ c f=1:=by rw[(m c f).1,G,F,r]
   have af:qv τ₂ c f=z6 τ₁ τ₂+√(z6 τ₁ τ₂^2-1):=by rw[(m c f).2,G,F,heq]
   have V:0≤p:=by
    have ai:qv τ₂ 1 0≤p*qv τ₁ 1 0:=by exact_mod_cast q 1 0
    have ac:0<qv τ₁ 1 0:=by
     rw[show qv τ₁ 1 0=(τ₁.re^2 + τ₁.im^2) / τ₁.im by unfold qv;ring]
     exact div_pos (by positivity) h₁
    have ab:0<qv τ₂ 1 0:=by
     rw[show qv τ₂ 1 0=(τ₂.re^2 + τ₂.im^2) / τ₂.im by unfold qv;ring]
     exact div_pos (by positivity) h₂
    exact nonneg_of_mul_nonneg_left (ab.le.trans ai) ac
   let l:ℕ→ℝ:=fun n=>(round (((n+1:ℕ):ℝ)*c):ℤ)/((n+1:ℕ):ℝ)
   let k:ℕ→ℝ:=fun n=>(round (((n+1:ℕ):ℝ)*f):ℤ)/((n+1:ℕ):ℝ)
   have h:∀ γ:ℝ,Tendsto (fun n:ℕ=>((round (((n+1:ℕ):ℝ)*γ):ℤ):ℝ)/((n+1:ℕ):ℝ))
    atTop (𝓝 γ):=fun γ=>by
    rw[Metric.tendsto_atTop];intro ε hε;obtain⟨N,hN⟩:=exists_nat_gt (1/ε);refine⟨N,fun n hn=>?_⟩
    have g:(0:ℝ)<((n+1:ℕ):ℝ):=cast_pos.mpr (Nat.succ_pos n)
    rw[rDE,show((round (((n+1:ℕ):ℝ)*γ):ℤ):ℝ)/((n+1:ℕ):ℝ)-γ =
     (((round (((n+1:ℕ):ℝ)*γ):ℤ):ℝ)-((n+1:ℕ):ℝ)*γ)/((n+1:ℕ):ℝ) by
      field_simp[g.ne'],abs_div,abs_of_pos g,aSC]
    have hr : |((n+1:ℕ):ℝ)*γ-(round (((n+1:ℕ):ℝ)*γ):ℤ)|≤1/2 :=abs_sub_round _
    have h1:1/((n+1:ℕ):ℝ)<ε:=by
     rw[div_lt_iff₀ g];have ah:=(div_lt_iff₀ hε).mp hN
     have z:(N:ℝ)<((n+1:ℕ):ℝ):=by exact_mod_cast Nat.lt_succ_of_le hn
     rw[mul_comm];exact ah.trans (mul_lt_mul_of_pos_right z hε)
    have hr2 : |((n+1:ℕ):ℝ)*γ-(round (((n+1:ℕ):ℝ)*γ):ℤ)| /((n+1:ℕ):ℝ)≤1/((n+1:ℕ):ℝ) :=
     dlR (hr.trans (by norm_num)) g.le
    linarith
   have Q:∀ τ : K,Continuous (fun w:ℝ×ℝ=>qv τ w.1 w.2):=fun τ =>
    ((((cc0.mul (cf1.pow 2)).sub ((cc0.mul cf1).mul cf2)).add
     (cf2.pow 2))).div_const τ.im
   have s:∀ n:ℕ,qv τ₂ (l n) (k n)≤p*qv τ₁ (l n) (k n):=fun n=>by
    have g:(0:ℝ)<((n+1:ℕ):ℝ):=cast_pos.mpr (Nat.succ_pos n);let U:ℤ:=round (((n+1:ℕ):ℝ)*c)
    let S:ℤ:=round (((n+1:ℕ):ℝ)*f)
    have M:∀ τ : K,qv τ ((U:ℝ)/((n+1:ℕ):ℝ)) ((S:ℝ)/((n+1:ℕ):ℝ))=qv τ U S/((n+1:ℕ):ℝ)^2:=fun τ=>by
     unfold qv;field_simp[g.ne']
    change qv τ₂ ((U:ℝ)/((n+1:ℕ):ℝ)) ((S:ℝ)/((n+1:ℕ):ℝ)) ≤
     p*qv τ₁ ((U:ℝ)/((n+1:ℕ):ℝ)) ((S:ℝ)/((n+1:ℕ):ℝ))
    rw[M τ₂,M τ₁,←mul_div_assoc];exact dlR (q U S) (sqN _)
   let P:ℕ→ℝ×ℝ:=fun n=>(l n,k n);have hP:Tendsto P atTop (𝓝 (c,f)):=(h c).prodMk_nhds (h f)
   have aa:Tendsto (fun n=>qv τ₂ (P n).1 (P n).2) atTop (𝓝 (qv τ₂ c f)) :=
    ((Q τ₂).tendsto (c,f)).comp hP
   have Y:Tendsto (fun n=>p*qv τ₁ (P n).1 (P n).2) atTop (𝓝 (p*qv τ₁ c f)) :=
    tcN.mul (((Q τ₁).tendsto (c,f)).comp hP)
   have ht:qv τ₂ c f≤p*qv τ₁ c f :=le_of_tendsto_of_tendsto aa Y (eFA s);rwa[ag,mul_one,af] at ht
 · rw[(m a b).1,(m a b).2];exact(ae _ _).trans (mlR hK (by positivity))
private lemma ju {τ₁ τ₂ : K} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
 kN (qb τ₁ h₁) (qb τ₂ h₂) (dRf I2 qr ∞) (exp (xJ τ₁ τ₂)):=by
 obtain⟨U,S,Q,F,n,B,r⟩:=wb τ₁ τ₂ h₁ h₂;obtain⟨G,_⟩:=ki F n B (vr h₁ h₂)
 refine⟨one_le_exp (x4 h₁ h₂),fun p u v hu X y=>?_⟩
 obtain⟨x,V⟩:=qRp p;have E:p=qd x:=V.symm;subst E
 have q:∀ w:TSp I2 (qd x),mfderiv I2 I2 (dRf I2 qr ∞) (qd x) w=w:=fun w=>by
  change mfderiv I2 I2 (id:qr→qr) (qd x) w=w;rw[mfderiv_id];rfl
 change (qb τ₂ h₂).inner (qd x) _ _≤_*sqrt
  ((qb τ₂ h₂).inner (qd x) _ _*(qb τ₂ h₂).inner (qd x) _ _ - (qb τ₂ h₂).inner (qd x) _ _^2)
 rw[q u,q v];let c:E2:=u;let m:E2:=v;have s:∀(τ : K) (hτ : 0 < τ.im) (w:E2),
  (qb τ hτ).inner (qd x) w w=τ.im*qv τ (-w 1) (w 0):=fun τ hτ w=>by
  rw[qD];obtain⟨hE,P,O⟩:=zM τ hτ x;rw[hE,P,O,v3];field_simp[hτ.ne'];ring
 have k:∀(τ : K) (hτ : 0 < τ.im) (b a:E2),(qb τ hτ).inner (qd x) b a =
   b 0*a 0 + τ.re*(b 0*a 1+b 1*a 0) +
   (τ.re^2 + τ.im^2)*(b 1*a 1):=fun τ hτ b a=>by
  rw[qD];obtain⟨hE,P,O⟩:=zM τ hτ x;rw[hE,P,O,one_mul]
 have g:∀(τ : K) (hτ : 0 < τ.im),(qb τ hτ).inner (qd x) u u*(qb τ hτ).inner (qd x) v v -
  (qb τ hτ).inner (qd x) u v^2 =
  τ.im^2*(c 0*m 1-c 1*m 0)^2:=fun τ hτ=>by
  rw[k τ hτ c c,k τ hτ m m,k τ hτ c m];ring
 have l:(c 0*m 1-c 1*m 0)^2=τ₁.im⁻¹^2:=by
  have M:=g τ₁ h₁;rw[hu,X,y] at M;field_simp[h₁.ne'];linarith
 have N:√((qb τ₂ h₂).inner (qd x) u u *(qb τ₂ h₂).inner (qd x) v v -
  (qb τ₂ h₂).inner (qd x) u v^2)=τ₂.im / τ₁.im:=by
  rw[g τ₂ h₂,l,show τ₂.im^2 * τ₁.im⁻¹^2=(τ₂.im / τ₁.im)^2 by ring,
   sqrt_sq (by positivity)]
 rw[N,s τ₂ h₂ c,jC h₁ h₂];have z:qv τ₁ (-(c 1)) (c 0)=τ₁.im⁻¹:=by
  have:=s τ₁ h₁ c;rw[hu] at this;field_simp[h₁.ne'] at this ⊢;linarith
 have f:qv τ₂ (-(c 1)) (c 0) ≤(z6 τ₁ τ₂+√(z6 τ₁ τ₂^2-1))*qv τ₁ (-(c 1)) (c 0):=by
  rw[(r _ _).1,(r _ _).2];exact G _ _
 rw[z] at f;have hm:=mlL f h₂.le
 linarith[show τ₂.im*((z6 τ₁ τ₂+√(z6 τ₁ τ₂^2-1)) * τ₁.im⁻¹) =
  (z6 τ₁ τ₂+√(z6 τ₁ τ₂^2-1))*(τ₂.im / τ₁.im) by ring]
private lemma k5 {τ₁ τ₂ : K} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
 ze qu (qb τ₁ h₁) (qb τ₂ h₂)=(1/2)*xJ τ₁ τ₂:=by
 refine le_antisymm ?_ ?_
 · simpa[log_exp] using xx qu (zk qu) xI (ju h₁ h₂)
 · have h:=jo qu (one_le_exp (x4 h₁ h₂)) fun φ g _ c f=>(kg h₁ h₂ g).mp fun a b=>by
     have k:zI (qb τ₂ h₂) a b ≤g*zI (qb τ₁ h₁) a b:=jK c f a b;rwa[xZ τ₂ h₂,xZ τ₁ h₁] at k
   rwa[log_exp] at h
private lemma xa : (0 : ℝ) < I.im := by simp
private lemma vI : qn = qb I xa := by unfold qn qb;simp
private lemma wJ {f : ℝ} (F : 1 ≤ f) : zr qu (qb (I/(f:K)) (jf F)) qn =
  (1/2)*log f:=by
 have g:0 < f:=by linarith
 have hτ : 0<(I/(f:K)).im:=jf F;have B:qn=qb I xa:=vI;refine le_antisymm ?_ ?_
 · calc zr qu (qb (I/(f:K)) hτ) qn≤ze qu (qb (I/(f:K)) hτ) qn :=zy qu _ _
    _=(1/2)*log f:=by rw[B,k5 hτ xa,v8 F]
 · refine xW qu F fun φ K_ ac ab=>?_
   obtain⟨Φ,Ψ,p,q,r,s,E,U,P,n,m,y,M,G,_,_,_,Q,_⟩ :=xy φ;have ae:p*s-q*r=1:=Q ac;have N:=kv ab
   have k:∀ x,qd (Φ x)=φ.symm.symm (qd x):=P
   have V:s≠0∨r≠0:=by by_contra h;obtain⟨h1,h2⟩:=not_or.mp h;simp[not_not.mp h1,not_not.mp h2] at ae
   have O:∀ c d:ℤ,qv (I/(f:K)) c d=(c:ℝ)^2/f+f*(d:ℝ)^2 :=
    fun c d=>by
     unfold qv;have Y:(I/(f:K)).re=0:=wI f;have ad:(I/(f:K)).im=f⁻¹:=wi f
     rw[Y,ad];field_simp[g.ne'];ring
   have l:qW qn (fun x:E2=>x 0)=1 ∧qW qn (fun x:E2=>x 1)=1:=by
    have af:∀ x:E2,q2 qn (fun z:E2=>z 0) x=1:=fun x=>by
     rw[B,z8 I xa];have hf:fderiv ℝ (fun z:E2=>z 0) x =(proj (0:Fin 2):E2 →L[ℝ] ℝ) :=
      ((proj (0:Fin 2):E2 →L[ℝ] ℝ).hasFDerivAt (x:=x)).fderiv
     rw[hf];simp[qv]
    have S:∀ x:E2,q2 qn (fun z:E2=>z 1) x=1:=fun x=>by
     rw[B,z8 I xa];have hf:fderiv ℝ (fun z:E2=>z 1) x =(proj (1:Fin 2):E2 →L[ℝ] ℝ) :=
      ((proj (1:Fin 2):E2 →L[ℝ] ℝ).hasFDerivAt (x:=x)).fderiv
     rw[hf];simp[qv]
    exact⟨by unfold qW;simp[af],by unfold qW;simp[S]⟩
   rcases V with hs | hr
   · have h1:=xS N U E n k y m (qc 1) (fun a b=>⟨b,fun x=>by simp[qa]⟩)
     have h2:=xR (qb (I/(f:K)) hτ) (a:=q) (b:=s) ((qc 1).comp E)
      (fun x=>by simpa[qa] using cAg (fun w:E2=>w 1) (M x))
      (fun x=>by simpa[qa] using cAg (fun w:E2=>w 1) (G x))
     rw[xZ,O] at h2;rw[l.2,mul_one] at h1;have X:(1:ℝ)≤(s:ℝ)^2:=by
      have ag:(1:ℝ)≤|(s:ℝ)|:=by exact_mod_cast one_le_abs hs
      rw[←sq_abs];exact one_le_pow₀ ag
     linarith[le_mul_of_one_le_right g.le X,dvN (sqN (q:ℝ)) g.le]
   · have h1:=xS N U E n k y m (qc 0) (fun a b=>⟨a,fun x=>by simp[qa]⟩)
     have h2:=xR (qb (I/(f:K)) hτ) (a:=p) (b:=r) ((qc 0).comp E)
      (fun x=>by simpa[qa] using cAg (fun w:E2=>w 0) (M x))
      (fun x=>by simpa[qa] using cAg (fun w:E2=>w 0) (G x))
     rw[xZ,O] at h2;rw[l.1,mul_one] at h1;have aa:(1:ℝ)≤(r:ℝ)^2:=by
      have ah:(1:ℝ)≤|(r:ℝ)|:=by exact_mod_cast one_le_abs hr
      rw[←sq_abs];exact one_le_pow₀ ah
     linarith[le_mul_of_one_le_right g.le aa,dvN (sqN (p:ℝ)) g.le]
private def vR (t : ℝ) : ℝ := smoothTransition (2+2*t)*smoothTransition (2-2*t)
private lemma jE : ContDiff ℝ ∞ vR := (qS.comp (cd0.add (cd0.mul cdi))).mul
  (qS.comp (cd0.sub (cd0.mul cdi)))
private lemma ku (t : ℝ) : 0 ≤ vR t ∧ vR t ≤ 1 :=
 ⟨mlN (smoothTransition.nonneg _) (smoothTransition.nonneg _),
  mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
private lemma kt {t : ℝ} (a : |t| ≤ 1 / 2) : vR t = 1 := by
 obtain⟨h1,h2⟩:=abs_le.mp a;unfold vR
 rw[smoothTransition.one_of_one_le (by linarith),
  smoothTransition.one_of_one_le (by linarith),mul_one]
private lemma jZ {t : ℝ} (a : 1 ≤ |t|) : vR t = 0 := by
 unfold vR
 rcases le_abs.mp a with h | h
 · rw[smoothTransition.zero_of_nonpos (show 2-2*t≤0 by linarith),mul_zero]
 · rw[smoothTransition.zero_of_nonpos (show 2+2*t≤0 by linarith),zero_mul]
private def zK : ℝ := ∫ t in (-1 : ℝ)..1, vR t
private lemma xj : 1 ≤ zK ∧ zK ≤ 2 := by
 have a:=jE.continuous;refine⟨?_,?_⟩
 · have b:zK=(∫ t in (-1:ℝ)..(-1/2),vR t) +
    ((∫ t in (-1/2:ℝ)..(1/2),vR t)+∫ t in (1/2:ℝ)..1,vR t):=by
    unfold zK
    rw[iAj (a.intervalIntegrable _ _) (a.intervalIntegrable _ _),←iAj (a.intervalIntegrable _ _)
      (a.intervalIntegrable _ _)]
   have f:(∫ t in (-1/2:ℝ)..(1/2),vR t)=1:=by
    have h1:(∫ t in (-1/2:ℝ)..(1/2),vR t) =∫ _ in (-1/2:ℝ)..(1/2),(1:ℝ) :=iCg fun t c =>
      kt (abs_le.mpr (by
       rw[uIcc_of_le (by norm_num)] at c
       exact⟨by linarith[c.1],by linarith[c.2]⟩))
    rw[h1];simp;norm_num
   have hL:0≤∫ t in (-1:ℝ)..(-1/2),vR t :=iNn (by norm_num) fun t _=>(ku t).1
   have hR:0≤∫ t in (1/2:ℝ)..1,vR t :=iNn (by norm_num) fun t _=>(ku t).1;linarith
 · exact(iMo (by norm_num) (a.intervalIntegrable _ _)
    iIc fun t _=>(ku t).2).trans (by simp;norm_num)
private def qo (N : ℕ) (t : ℝ) : ℝ := vR ((N : ℝ) * (t - (round t : ℤ)))
private lemma qK {N : ℕ} (z : 3 ≤ N) : ContDiff ℝ ∞ (qo N) := by
 have y:(3:ℝ)≤N:=by exact_mod_cast z
 refine contDiff_iff_contDiffAt.mpr fun b=>?_
 let a:=round b
 by_cases h : |b-(a:ℝ)| < 7/16
 · have f:qo N =ᶠ[𝓝 b] fun t=>vR ((N:ℝ)*(t-(a:ℝ))):=by
    filter_upwards[bNh b (by norm_num:(0:ℝ)<1/32)] with t q
    have n : |t-b| < 1/32:=by simpa[rDE] using q
    have k : |t-(a:ℝ)| < 1/2 :=
     calc |t-a|=|(t-b)+(b-a)|:=by congr 1;ring
      _≤|t-b| + |b-a|:=abs_add_le _ _
      _ < 1/2:=by linarith
    unfold qo;rw[qs k]
   exact(jE.comp (cd0.mul (cdi.sub cd0))).contDiffAt.congr_of_eventuallyEq f
 · have m:(7/16:ℝ)≤|b-(a:ℝ)|:=le_of_not_gt h;have f:qo N =ᶠ[𝓝 b] fun _=>(0:ℝ):=by
    filter_upwards[bNh b (by norm_num:(0:ℝ)<1/32)] with t q
    have n : |t-b| < 1/32:=by simpa[rDE] using q
    have x:(3/8:ℝ)≤|t-(round t:ℤ)|:=by
     by_contra l
     have r : |t-(round t:ℤ)| < 3/8:=lt_of_not_ge l;have p : |b-(round t:ℤ)| < 7/16 :=
      calc |b-round t|=|(t-round t)-(t-b)|:=by congr 1;ring
       _≤|t-round t| + |t-b|:=abs_sub _ _
       _ < 7/16:=by linarith
     have s : |b-(a:ℝ)|≤1/2:=abs_sub_round b;have g : |((round t:ℤ):ℝ)-(a:ℝ)| < 1 :=
      calc |((round t:ℤ):ℝ)-(a:ℝ)|
      =|(b-(a:ℝ))-(b-(round t:ℤ))|:=by congr 1;ring
       _≤|b-(a:ℝ)| + |b-(round t:ℤ)|:=abs_sub _ _
       _ < 1:=by linarith
     have c : |round t-a| < (1:ℤ):=by exact_mod_cast g
     have heq:round t=a:=sub_eq_zero.mp (by have:=abs_lt.mp c;omega)
     exact not_lt_of_ge m (by rwa[heq] at p)
    unfold qo;refine jZ ?_;rw[abs_mul,abs_of_nonneg (cast_nonneg N)];nlinarith
   exact contDiffAt_const.congr_of_eventuallyEq f
private lemma q8 (N : ℕ) : Periodic (qo N) 1 := fun t => by
 unfold qo;have a:round (t+1)=round t+1:=by
  rw[round_eq,round_eq,show t+1+1/2=(t+1/2)+1 by ring,Int.floor_add_one]
 rw[a];push_cast;congr 2;ring
private lemma zJ (N : ℕ) (t : ℝ) : 0 ≤ qo N t ∧ qo N t ≤ 1 := ku _
private lemma xO {N : ℕ} (c : 0 < N) {t : ℝ}
 (b : 1 / (N : ℝ) ≤ |t - (round t : ℤ)|) : qo N t = 0 := by
 have a:(0:ℝ)<N:=cast_pos.mpr c;refine jZ ?_;rw[abs_mul,abs_of_pos a];exact(div_le_iff₀' a).mp b
private lemma wA {N : ℕ} (c : 0 < N) {t : ℝ}
 (b : |t - (round t : ℤ)| ≤ 1 / (2 * (N : ℝ))) : qo N t = 1 := by
 have a:(0:ℝ)<N:=cast_pos.mpr c;refine kt ?_;rw[abs_mul,abs_of_pos a];have:=mlL b a.le
 rwa[show(N:ℝ)*(1/(2*(N:ℝ)))=1/2 by field_simp[a.ne']] at this
private lemma js (N : ℕ) (k : ℤ) : qo N (k : ℝ) = 1 := by
 unfold qo;rw[round_intCast,sub_self,mul_zero];exact kt (by simp)
private lemma vi {N : ℕ} (k : 3 ≤ N) :
 (∫ t in 0..1,qo N t)=zK/(N:ℝ):=by
 have g:=(qK k).continuous;have f:(0:ℝ)<N:=cast_pos.mpr (by omega)
 have l:(3:ℝ)≤N:=by exact_mod_cast k
 have m:0<1/(N:ℝ):=by positivity
 have n:1/(N:ℝ)<1/2:=by rw[div_lt_div_iff₀ f (by norm_num)];linarith
 rw[←qL g (q8 N) (-1/2),
  show(-1/2:ℝ)+1=1/2 by norm_num,
  ←iAj (g.intervalIntegrable (-1/2) (-(1/N))) (g.intervalIntegrable (-(1/N)) (1/2)),
  ←iAj (g.intervalIntegrable (-(1/N)) (1/N)) (g.intervalIntegrable (1/N) (1/2))]
 have a:∀ t:ℝ,1/(N:ℝ)≤|t|→|t| < 1/2→qo N t=0:=fun t h1 h2=>by
  have c:round t=0:=qs (by simpa using h2);exact xO (by omega) (by simpa[c] using h1)
 have q:(∫ t in (-1/2:ℝ)..(-(1/(N:ℝ))),qo N t)=0:=by
  rw[iLe (by linarith),←rCS Ioo_ae_eq_Ioc]
  exact(sIC mIo fun t b =>a t (le_abs.mpr (inr (by linarith[b.2])))
    (abs_lt.mpr ⟨by linarith[b.1],by linarith[b.2]⟩)).trans (by simp)
 have p:(∫ t in (1/(N:ℝ))..(1/2),qo N t)=0:=by
  rw[iLe n.le,←rCS Ioo_ae_eq_Ioc]
  exact(sIC mIo fun t b =>a t (le_abs.mpr (inl b.1.le))
    (abs_lt.mpr ⟨by linarith[b.1],b.2⟩)).trans (by simp)
 have hM:(∫ t in (-(1/(N:ℝ)))..(1/(N:ℝ)),qo N t)=zK/(N:ℝ):=by
  have h:(∫ t in (-(1/(N:ℝ)))..(1/(N:ℝ)),qo N t) =∫ t in (-(1/(N:ℝ)))..(1/(N:ℝ)),vR ((N:ℝ)*t) :=
   iCg fun t b=>by
    rw[uIcc_of_le (by linarith)] at b
    have c:round t=0:=qs (by
      simp only[Int.cast_zero,sub_zero];exact abs_lt.mpr ⟨by linarith[b.1],by linarith[b.2]⟩)
    simp[qo,c]
  rw[h,integral_comp_mul_left (fun u=>vR u) f.ne',
   mul_neg,mul_one_div_cancel f.ne',smul_eq_mul,inv_mul_eq_div];rfl
 rw[q,p,hM];ring
private def qZ (A : ℝ) (m : ℕ) (s : ℝ) : ℝ := 1+(A-1)/zK*(m:ℝ)*qo m s
private def q7 (A : ℝ) (m : ℕ) (s w : ℝ) : ℝ := 1+(A-1)/zK*(m:ℝ)*qo m s*(1-qo (m^4) ((m:ℝ)*w))
private lemma z9 {A : ℝ} (hA : 1 ≤ A) {m : ℕ} (M : 5 ≤ m) : ContDiff ℝ ∞ (qZ A m) ∧
 ContDiff ℝ ∞ (fun z:ℝ×ℝ=>q7 A m z.1 z.2) ∧
 Periodic (qZ A m) 1 ∧
 (∀(s w:ℝ) (k l:ℤ),q7 A m (s+k) (w+l)=q7 A m s w) ∧
 (∀ s w:ℝ,1≤q7 A m s w∧q7 A m s w≤qZ A m s ∧qZ A m s≤1+(A-1)*(m:ℝ)) ∧
 (∀ s w:ℝ,1/(m:ℝ)≤|s-(round s:ℤ)| → q7 A m s w=1) ∧
 (∀(s:ℝ) (k:ℤ),q7 A m s ((k:ℝ)/(m:ℝ))=1):=by
 have p:1≤zK:=xj.1;have B:0<zK:=by linarith
 have n:3≤m^4:=by have:5^4≤m^4:=pow_le_pow_left M 4;omega
 have f:ContDiff ℝ ∞ (qZ A m) :=cd0.add (cd0.mul (qK (by omega)))
 have x:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>q7 A m z.1 z.2) :=
  cd0.add ((cd0.mul ((qK (by omega)).comp cd1)).mul (cd0.sub
    ((qK n).comp (cd0.mul cd2))))
 have g:Periodic (qZ A m) 1:=fun s=>by unfold qZ;rw[q8 m s]
 have G:∀(s w:ℝ) (k l:ℤ),q7 A m (s+k) (w+l)=q7 A m s w:=fun s w k l=>by
  unfold q7;have h1:=(q8 m).int_mul k s;have h2:=(q8 (m^4)).int_mul ((m:ℤ)*l) ((m:ℝ)*w)
  simp only[mul_one] at h1 h2;rw[show(m:ℝ)*(w+l)=(m:ℝ)*w+((m:ℤ)*l:ℤ) by push_cast;ring,h1,h2]
 have hbd:∀ s w:ℝ,1≤q7 A m s w∧q7 A m s w≤qZ A m s ∧qZ A m s≤1+(A-1)*(m:ℝ):=fun s w=>by
  have E:0≤(A-1)/zK*(m:ℝ):=by positivity
  obtain⟨b,y⟩:=zJ m s;obtain⟨r,q⟩:=zJ (m^4) ((m:ℝ)*w);refine⟨?_,?_,?_⟩
  · unfold q7;linarith[mlN (mlN E b) (sub_nonneg.mpr q)]
  · unfold q7 qZ;nlinarith[mlN (mlN E b) r]
  · unfold qZ;have h1:(A-1)/zK≤A-1:=div_le_self (by linarith) p
    have h2:(A-1)/zK*(m:ℝ)*qo m s≤(A-1)*(m:ℝ)*1 :=
     mul_le_mul (mlR h1 (cast_nonneg m)) y b (by positivity)
    linarith
 have c:∀ s w:ℝ,1/(m:ℝ)≤|s-(round s:ℤ)|→q7 A m s w=1:=fun s w F=>by
  unfold q7;rw[xO (by omega) F];ring
 have a:∀(s:ℝ) (k:ℤ),q7 A m s ((k:ℝ)/(m:ℝ))=1:=fun s k=>by
  have h:(0:ℝ)<m:=cast_pos.mpr (by omega);unfold q7;rw[mul_div_cancel₀ _ h.ne',js];ring
 exact⟨f,x,g,G,hbd,c,a⟩
private lemma xB {A : ℝ} (hA : 1 ≤ A) {m : ℕ} (hm : 5 ≤ m) : (∫ s in 0..1,qZ A m s)=A ∧
 (∫ w in 0..1,∫ s in 0..1,q7 A m s w) =A-(A-1)*zK/(m:ℝ)^4 ∧
 (∀ s:ℝ,(∫ w in 0..1,(q7 A m s w)⁻¹) ≤(qZ A m s)⁻¹+2/(m:ℝ)^3) ∧
 (∫ w in 0..1,∫ s in 0..1,qZ A m s^2/q7 A m s w) ≤A+2*(1+(A-1)*(m:ℝ))^2/(m:ℝ)^3:=by
 obtain⟨h,G,_,_,hbd,_,_⟩:=z9 hA hm;have E:0<zK:=lLe z1p xj.1;have x:(0:ℝ)<m:=cast_pos.mpr (by omega)
 have B:3≤m^3:=by have:5^3≤m^3:=pow_le_pow_left hm 3;omega
 have y:3≤m^4:=by have:5^4≤m^4:=pow_le_pow_left hm 4;omega
 have P:(∫ s in 0..1,qZ A m s)=A:=by
  unfold qZ
  rw[integral_add iIc
   (((qK (by omega)).continuous.intervalIntegrable 0 1).const_mul _),
   iCl,vi (by omega)]
  simp;field_simp[E.ne',x.ne'];ring
 have O:∀(N:ℕ),3≤N →(∫ w in 0..1,qo N ((m:ℝ)*w))=zK/(N:ℝ):=fun N hN=>by
  have h1:=zG (qK hN).continuous (q8 N) (k:=(m:ℤ)) (by omega);push_cast at h1;rw[h1,vi hN]
 have hI:(∫ w in 0..1,∫ s in 0..1,q7 A m s w) =A-(A-1)*zK/(m:ℝ)^4:=by
  have q:∀ w:ℝ,(∫ s in 0..1,q7 A m s w) =1+(A-1)*(1-qo (m^4) ((m:ℝ)*w)):=fun w=>by
   have heq:(fun s=>q7 A m s w)=fun s =>
    1+((A-1)/zK*(m:ℝ)*(1-qo (m^4) ((m:ℝ)*w)))*qo m s :=
    funext fun s=>by unfold q7;ring
   simp_rw[heq]
   rw[integral_add iIc
    (((qK (by omega)).continuous.intervalIntegrable 0 1).const_mul _),
    iCl,vi (by omega)]
   simp;field_simp[E.ne',x.ne']
  simp_rw[q]
  have F:Continuous (fun w:ℝ=>qo (m^4) ((m:ℝ)*w)) :=
   (qK y).continuous.comp (cc0.mul ci0)
  rw[integral_add iIc
   ((iIc.sub (F.intervalIntegrable 0 1)).const_mul _),
   iCl,
   integral_sub iIc (F.intervalIntegrable 0 1),
   O (m^4) y]
  simp;ring
 have n:∀ u:ℝ,qo (m^4) u≠0→qo (m^3) u=1:=fun u hu=>by
  have X : |u-(round u:ℤ)| < 1/((m^4:ℕ):ℝ):=by
   by_contra Y;exact hu (xO (by positivity) (le_of_not_gt Y))
  refine wA (by positivity) (X.le.trans ?_)
  push_cast;rw[one_div_le_one_div (by positivity) (by positivity)]
  have hm2:(2:ℝ)≤m:=by exact_mod_cast (show 2≤m by omega)
  nlinarith[show(0:ℝ)<(m:ℝ)^3 by positivity]
 have c:Continuous (fun w:ℝ=>qo (m^3) ((m:ℝ)*w)) :=(qK B).continuous.comp (cc0.mul ci0)
 have l:(∫ w in 0..1,qo (m^3) ((m:ℝ)*w))≤2/(m:ℝ)^3:=by
  rw[O (m^3) B];push_cast;exact dlR xj.2 (by positivity)
 have r:∀ s:ℝ,(∫ w in 0..1,(q7 A m s w)⁻¹) ≤(qZ A m s)⁻¹+2/(m:ℝ)^3:=fun s=>by
  have p:∀ w:ℝ,(q7 A m s w)⁻¹ ≤(qZ A m s)⁻¹+qo (m^3) ((m:ℝ)*w):=fun w=>by
   by_cases h0:qo (m^4) ((m:ℝ)*w)=0
   · have he:q7 A m s w=qZ A m s:=by unfold q7 qZ;rw[h0];ring
     rw[he];linarith[(zJ (m^3) ((m:ℝ)*w)).1]
   · rw[n _ h0];have h1:(q7 A m s w)⁻¹≤1:=inv_le_one_of_one_le₀ (hbd s w).1
     have h2:0≤(qZ A m s)⁻¹ :=inv_nonneg.mpr (by linarith[(hbd s w).1,(hbd s w).2.1]);linarith
  have S:Continuous (fun w:ℝ=>(q7 A m s w)⁻¹) :=(G.continuous.comp (prodMk_right s)).inv₀
    fun w=>(lLe z1p (hbd s w).1).ne'
  refine(iMo z01 (S.intervalIntegrable 0 1)
   (iIc.add (c.intervalIntegrable 0 1)) fun w _=>p w).trans ?_
  rw[integral_add iIc (c.intervalIntegrable 0 1)];simp;linarith
 have U:(∫ w in 0..1,∫ s in 0..1,qZ A m s^2/q7 A m s w) ≤A+2*(1+(A-1)*(m:ℝ))^2/(m:ℝ)^3:=by
  let M:ℝ:=1+(A-1)*(m:ℝ)
  have p:∀ s w:ℝ,qZ A m s^2/q7 A m s w ≤qZ A m s+M^2*qo (m^3) ((m:ℝ)*w):=fun s w=>by
   have Q:0<qZ A m s:=by linarith[(hbd s w).1,(hbd s w).2.1]
   by_cases h0:qo (m^4) ((m:ℝ)*w)=0
   · have he:q7 A m s w=qZ A m s:=by unfold q7 qZ;rw[h0];ring
     rw[he,sq,mul_div_cancel_right₀ _ Q.ne'];linarith[mlN (sqN M) (zJ (m^3) ((m:ℝ)*w)).1]
   · rw[n _ h0,mul_one];have h1:qZ A m s^2/q7 A m s w≤qZ A m s^2 :=div_le_self (sqN _) (hbd s w).1
     have h2:qZ A m s^2≤M^2 :=pow_le_pow_left₀ Q.le (hbd s w).2.2 2;linarith
  have V:Continuous (fun z:ℝ×ℝ=>qZ A m z.1^2/q7 A m z.1 z.2) :=
   ((h.continuous.comp cf1).pow 2).div G.continuous fun z=>(lLe z1p (hbd z.1 z.2).1).ne'
  refine(xG V ((h.continuous.comp cf1).add (cc0.mul (c.comp cf2))) p).trans ?_
  refine le_of_eq_of_le (b:=∫ w in 0..1,(A+M^2*qo (m^3) ((m:ℝ)*w))) (iCg fun w _=>by
    have ha:=integral_add (μ:=volume) (a:=(0:ℝ)) (b:=1)
     (f:=qZ A m) (g:=fun _=>M^2*qo (m^3) ((m:ℝ)*w))
     (h.continuous.intervalIntegrable 0 1) iIc
    simpa[P] using ha) ?_
  rw[integral_add iIc ((c.intervalIntegrable 0 1).const_mul _),
   iCl,integral_const,sub_zero,
   smul_eq_mul,one_mul]
  have hm1:=mlL l (sqN M);linarith[show M^2*(2/(m:ℝ)^3)=2*M^2/(m:ℝ)^3 by ring]
 exact⟨P,hI,r,U⟩
private def zx (g : qB qr) (x : E2) : ℝ := √(xe g x*x1 g x-xF g x^2)
private lemma ky (g : qB qr) (x : E2) : 0 < zx g x := sqrt_pos.mpr (vw g x)
private lemma kP (g : qB qr) : Continuous (zx g) := by
 obtain⟨hE,b,a⟩:=xg g
 exact Continuous.sqrt ((hE.continuous.mul a.continuous).sub (b.continuous.pow 2))
private def qj (g : qB qr) : ℝ := ∫ y in 0..1,∫ x in 0..1,zx g (e2 x y)
private lemma zd (g : qB qr) : 0 < qj g := by
 have b:Continuous (fun w:ℝ×ℝ=>zx g (e2 w.1 w.2)) :=(kP g).comp (qC (n:=∞) cd1 cd2).continuous
 have a:∀ y:ℝ,0<∫ x in 0..1,zx g (e2 x y):=fun y =>integral_pos z1p
   (b.comp (prodMk_left y)).continuousOn
   (fun x _=>(ky g (e2 x y)).le) ⟨0,⟨le_rfl,z01⟩,ky g (e2 0 y)⟩
 exact integral_pos z1p (cPI (f:=fun y x=>zx g (e2 x y)) (b.comp csw) 0 1).continuousOn
  (fun y _=>(a y).le) ⟨0,⟨le_rfl,z01⟩,a 0⟩
private lemma vG (τ : K) (hτ : 0 < τ.im) : qj (qb τ hτ) = τ.im := by
 have a:∀ x:E2,zx (qb τ hτ) x=τ.im:=fun x=>by
  obtain⟨hE,c,b⟩:=zM τ hτ x
  unfold zx;rw[hE,c,b,show 1*(τ.re^2 + τ.im^2) - τ.re^2=τ.im^2 by ring,
   sqrt_sq hτ.le]
 unfold qj;simp[a]
private def qV (g : qB qr) (f : E2 → ℝ) (l : ContDiff ℝ ∞ f)
 (k : ∀ x, 0 < f x) (c : ∀ x a b, f (x + qa a b) = f x) : qB qr :=
 k8 (fun x=>f x^2*xe g x) (fun x=>f x^2*xF g x) (fun x=>f x^2*x1 g x)
  ((l.pow 2).mul (xg g).1) ((l.pow 2).mul (xg g).2.1)
  ((l.pow 2).mul (xg g).2.2)
  (fun x a b=>by dsimp[xe];rw[c,q5])
  (fun x a b=>by dsimp[xF];rw[c,q5])
  (fun x a b=>by dsimp[x1];rw[c,q5])
  (fun x=>⟨mul_pos (sq_pos_of_pos (k x)) (g.pos (qd x) (e2 1 0) fun h =>
   one_ne_zero ((wc 1 0).symm.trans (cAg (fun w:E2=>w 0) (show e2 1 0=0 from h)))),
   by rw[show f x^2*xe g x*(f x^2*x1 g x)-(f x^2*xF g x)^2 =f x^4*(xe g x*x1 g x-xF g x^2) by ring]
      exact mul_pos (pow_pos (k x) 4) (vw g x)⟩)
private lemma xf (g : qB qr) (x : E2) {f c b a : E2} (hu : f = c) (h : b = a) :
 g.inner (qd x) f b=g.inner (qd x) c a:=by subst hu h;rfl
private lemma qR (g : qB qr) {c : E2 → ℝ} (k : ContDiff ℝ ∞ c)
 (f : ∀ x, 0 < c x) (h : ∀ x a b, c (x + qa a b) = c x) (x u v : E2) :
 (qV g c k f h).inner (qd x) u v=c x^2*g.inner (qd x) u v:=by
 rw[qD g];unfold qV;change (qM (c x^2*xe g x) (c x^2*xF g x) (c x^2*x1 g x) u) v=_;simp[qM];ring
private lemma xh (g : qB qr) {h : E2 → ℝ} (k : ContDiff ℝ ∞ h)
 (c : ∀ x, 0 < h x) (f : ∀ x a b, h (x + qa a b) = h x) (x : E2) :
 zx (qV g h k c f) x=h x^2*zx g x:=by
 have hE:xe (qV g h k c f) x=h x^2*xe g x:=by simpa[xe] using qR g k c f x (e2 1 0) (e2 1 0)
 have m:xF (qV g h k c f) x=h x^2*xF g x:=by simpa[xF] using qR g k c f x (e2 1 0) (e2 0 1)
 have l:x1 (qV g h k c f) x=h x^2*x1 g x:=by simpa[x1] using qR g k c f x (e2 0 1) (e2 0 1)
 unfold zx;rw[hE,m,l,
  show h x^2*xe g x*(h x^2*x1 g x)-(h x^2*xF g x)^2 =(h x^2)^2*(xe g x*x1 g x-xF g x^2) by ring,
  sqrt_mul (by positivity),sqrt_sq (sqN _)]
private def qp (g : qB qr) (a b : ℤ) : ℝ :=
 sInf {L:ℝ | ∃ c:ℝ→E2,ContDiff ℝ ∞ c∧c 1=c 0+qa a b∧L=xD g (qd∘c)}
private lemma zf (g : qB qr) (a b : ℤ) : 0 ≤ qp g a b := sInf_nonneg fun _ ⟨_,_,_,c⟩=>c▸x9 g _
private lemma xU (g : qB qr) {a b : ℤ} {σ : ℝ → E2} (f : ContDiff ℝ ∞ σ)
 (c : σ 1 = σ 0 + qa a b) : qp g a b ≤ xD g (qd ∘ σ) :=
 csInf_le ⟨0,fun _ ⟨_,_,_,h⟩=>h▸x9 g _⟩ ⟨σ,f,c,rfl⟩
private lemma kX (g : qB qr) (a b : ℤ) {B : ℝ}
 (h : ∀ σ : ℝ → E2, ContDiff ℝ ∞ σ → σ 1 = σ 0 + qa a b → B ≤ xD g (qd ∘ σ)) :
 B≤qp g a b :=
 le_csInf ⟨_,fun t:ℝ=>t•qa a b,cdi.smul cd0,by simp,rfl⟩ fun _ ⟨σ,c,he,f⟩=>f▸h σ c he
private def vj (g : qB qr) (a b : ℤ) : Set ℝ := {R:ℝ | ∃(h:E2 → ℝ) (m:ContDiff ℝ ∞ h) (c:∀ x,0<h x)
  (f:∀ x k l,h (x+qa k l)=h x),
  R=qp (qV g h m c f) a b^2 /qj (qV g h m c f)}
private def zh (g : qB qr) (a b : ℤ) : ℝ := sSup (vj g a b)
private lemma zz (g : qB qr) (a b : ℤ) (hbd : BddAbove (vj g a b)) :
 qp g a b^2/qj g≤zh g a b:=by
 have n:qp g a b^2/qj g∈vj g a b:=by
  refine⟨fun _=>1,cd0,fun _=>z1p,fun _ _ _=>rfl,?_⟩
  set l:=qV g (fun _=>1) cd0 (fun _=>z1p) (fun _ _ _=>rfl)
  have k:∀ f:ℝ→E2,ContDiff ℝ ∞ f→xD l (qd∘f)=xD g (qd∘f) :=
   fun f h=>by
    rw[qT l h,qT g h];refine iCg fun t _=>?_
    have r:l.inner (qd (f t)) (deriv f t) (deriv f t) =g.inner (qd (f t)) (deriv f t) (deriv f t) :=
     (qR g cd0 (fun _=>z1p) (fun _ _ _=>rfl) (f t) (deriv f t) (deriv f t)).trans
      ((cAg (fun c:ℝ=>c*g.inner (qd (f t)) (deriv f t) (deriv f t)) (one_pow 2)).trans (one_mul _))
    exact cAg sqrt r
  have m:qp l a b=qp g a b:=by
   unfold qp;congr 1;ext L
   exact⟨fun⟨f,h,he,q⟩=>⟨f,h,he,q.trans (k f h)⟩,fun⟨f,h,he,q⟩=>⟨f,h,he,q.trans (k f h).symm⟩⟩
  have p:qj l=qj g:=by unfold qj;simp[l,xh]
  rw[m,p]
 exact le_csSup hbd n
private lemma vt (g : qB qr) (a b : ℤ) {M : ℝ} (_hM : 0 ≤ M)
 (p : ∀ (f : E2 → ℝ) (c : ContDiff ℝ ∞ f) (h : ∀ x, 0 < f x) (m : ∀ x k l, f (x + qa k l) = f x),
  qp (qV g f c h m) a b ^ 2 / qj (qV g f c h m) ≤ M) :
 BddAbove (vj g a b)∧zh g a b≤M:=by
 have hbd:BddAbove (vj g a b):=⟨M,fun _ ⟨f,c,r,n,s⟩=>s▸p f c r n⟩
 have q:(vj g a b).Nonempty :=⟨_,fun _=>1,cd0,fun _=>z1p,fun _ _ _=>rfl,rfl⟩
 exact⟨hbd,csSup_le q fun _ ⟨f,c,r,n,s⟩=>s▸p f c r n⟩
private lemma zA (τ : K) (hτ : 0 < τ.im) (x v : E2) :
 (qb τ hτ).inner (qd x) v v=(v 0+v 1 * τ.re)^2+(v 1 * τ.im)^2:=by
 rw[qD];obtain⟨hE,b,a⟩:=zM τ hτ x;rw[hE,b,a];ring
private lemma z3 {f w : ℝ × ℝ → ℝ} (hf : Continuous f) (k : Continuous w) (c : ∀ p, 0 ≤ w p) :
 (∫ y in 0..1,∫ x in 0..1,f (x,y)*w (x,y))^2 ≤(∫ y in 0..1,∫ x in 0..1,f (x,y)^2*w (x,y)) *
  (∫ y in 0..1,∫ x in 0..1,w (x,y)):=by
 let A:=∫ y in 0..1,∫ x in 0..1,f (x,y)^2*w (x,y);let B:=∫ y in 0..1,∫ x in 0..1,f (x,y)*w (x,y)
 let C:=∫ y in 0..1,∫ x in 0..1,w (x,y)
 have l:0≤A:=iNn z01 fun y _ =>iNn z01 fun x _=>mlN (sqN _) (c (x,y))
 have a:∀ t:ℝ,0≤A*t^2+2*B*t+C:=fun t=>by
  have h1:Continuous (fun p:ℝ×ℝ=>f p^2*w p):=(hf.pow 2).mul k
  have h2:Continuous (fun p:ℝ×ℝ=>f p*w p):=hf.mul k
  have g:0≤∫ y in 0..1,∫ x in 0..1,(t*f (x,y)+1)^2*w (x,y) :=iNn z01 fun y _ =>
    iNn z01 fun x _ =>mlN (sqN _) (c (x,y))
  have b:∀ y:ℝ,(∫ x in 0..1,(t*f (x,y)+1)^2*w (x,y)) =t^2*(∫ x in 0..1,f (x,y)^2*w (x,y)) +
   2*t*(∫ x in 0..1,f (x,y)*w (x,y)) +
   ∫ x in 0..1,w (x,y):=fun y=>by
   have heq:(fun x=>(t*f (x,y)+1)^2*w (x,y))=fun x =>
    (t^2*(f (x,y)^2*w (x,y))+(2*t)*(f (x,y)*w (x,y)))+w (x,y) :=
    funext fun x=>by ring
   simp_rw[heq];have r:=xY h1 y 0 1;have q:=xY h2 y 0 1;have z:=xY k y 0 1
   rw[integral_add ((r.const_mul _).add (q.const_mul _)) z,
    integral_add (r.const_mul _) (q.const_mul _),
    iCl,iCl]
  simp_rw[b] at g
  have n:IntervalIntegrable (fun y=>∫ x in 0..1,f (x,y)^2*w (x,y)) volume 0 1 :=(cPI
    (f:=fun y x=>f (x,y)^2*w (x,y))
    (h1.comp csw) 0 1).intervalIntegrable 0 1
  have m:IntervalIntegrable (fun y=>∫ x in 0..1,f (x,y)*w (x,y)) volume 0 1 :=(cPI
    (f:=fun y x=>f (x,y)*w (x,y))
    (h2.comp csw) 0 1).intervalIntegrable 0 1
  have s:IntervalIntegrable (fun y=>∫ x in 0..1,w (x,y)) volume 0 1 :=(cPI
    (f:=fun y x=>w (x,y)) (k.comp csw) 0 1).intervalIntegrable 0 1
  rw[integral_add ((n.const_mul _).add (m.const_mul _)) s,
   integral_add (n.const_mul _) (m.const_mul _),
   iCl,iCl] at g
  dsimp[A,B,C];linarith
 by_cases hA:A=0
 · by_cases hB:B=0
   · change B^2≤A*C;rw[hB,hA];norm_num
   · exfalso;have:=a (-(C+1)/(2*B))
     rw[hA,zero_mul,zero_add,show 2*B*(-(C+1)/(2*B))=-(C+1) by field_simp[hB]] at this;linarith
 · have h:0<A:=lLN l (nSy hA);have hq:=mlN h.le (a (-B/A))
   have hs:A*(A*(-B/A)^2+2*B*(-B/A)+C)=A*C-B^2:=by field_simp[h.ne'];ring
   linarith
private lemma xQ (τ : K) (hτ : 0 < τ.im) (a b : ℤ) :
 qp (qb τ hτ) a b=√(τ.im*qv τ (-b) a):=by
 have heq : τ.im*qv τ (-b) a=((a:ℝ)+(b:ℝ) * τ.re)^2+((b:ℝ) * τ.im)^2:=by rw[v3];field_simp[hτ.ne']
 rw[heq];let k:=√(((a:ℝ)+(b:ℝ) * τ.re)^2+((b:ℝ) * τ.im)^2)
 refine le_antisymm ?_ (kX _ a b fun σ g p=>?_)
 · refine(xU _ (σ:=fun t:ℝ=>t•qa a b) (cdi.smul cd0) (by simp)).trans_eq ?_
   rw[qT (σ:=fun t:ℝ=>t•qa a b) _ (cdi.smul cd0)]
   have M:∀ t:ℝ,√((qb τ hτ).inner (qd (t•qa a b)) (deriv (fun s:ℝ=>s•qa a b) t)
    (deriv (fun s:ℝ=>s•qa a b) t))=k:=fun t=>by
    have hd:deriv (fun s:ℝ=>s•qa a b) t=qa a b:=by
     simpa using((dId t).smul_const (qa a b)).deriv
    exact cAg sqrt ((xf _ _ hd hd).trans ((zA τ hτ _ (qa a b)).trans (by simp[qa])))
   simp[M,k]
 · rw[qT _ g];change k≤_
   by_cases hL:k=0
   · rw[hL];exact iNn z01 fun _ _=>srN _
   · have y:0<k:=lLN (srN _) (nSy hL)
     have N:k^2=((a:ℝ)+(b:ℝ) * τ.re)^2+((b:ℝ) * τ.im)^2 :=sq_sqrt (by positivity)
     let f:=((a:ℝ)+(b:ℝ) * τ.re)/k;let c:=((b:ℝ) * τ.im)/k
     have r:f^2+c^2=1:=by dsimp[f,c];field_simp[y.ne'];linarith
     let φ:E2 →L[ℝ] ℝ:=(f+c*0)•(proj (0:Fin 2):E2 →L[ℝ] ℝ) +
      (f * τ.re+c * τ.im)•(proj (1:Fin 2):E2 →L[ℝ] ℝ)
     have F:∀ t:ℝ,φ (deriv σ t) ≤√((qb τ hτ).inner (qd (σ t)) (deriv σ t) (deriv σ t)):=fun t=>by
      have G:(qb τ hτ).inner (qd (σ t)) (deriv σ t) (deriv σ t) =
       ((deriv σ t) 0+(deriv σ t) 1 * τ.re)^2+((deriv σ t) 1 * τ.im)^2 :=
       zA τ hτ (σ t) (deriv σ t)
      rw[G];set z:=(deriv σ t) 0;set l:=(deriv σ t) 1
      have B:φ (deriv σ t)=f*(z+l * τ.re)+c*(l * τ.im):=by simp[φ,z,l];ring
      rw[B]
      by_cases hn:f*(z+l * τ.re)+c*(l * τ.im)≤0
      · exact hn.trans (srN _)
      · rw[←sqrt_sq (le_of_not_ge hn)];exact srL (by nlinarith[sqN (f*(l * τ.im)-c*(z+l * τ.re)),r])
     have x:Continuous (deriv σ) :=(g.of_le (by simp):ContDiff ℝ 1 σ).continuous_deriv le_rfl
     have m:IntervalIntegrable (fun t=>φ (deriv σ t)) volume 0 1 :=
      (φ.continuous.comp x).intervalIntegrable 0 1
     have n:(∫ t in 0..1,φ (deriv σ t))=k:=by
      have q:∀ t∈uIcc (0:ℝ) 1,HasDerivAt (fun s=>φ (σ s)) (φ (deriv σ t)) t :=
       fun t _=>φ.hasFDerivAt.comp_hasDerivAt t (g.differentiable qe t).hasDerivAt
      rw[iFt q m];rw[p,map_add,add_sub_cancel_left];dsimp[φ,qa,f,c];simp;field_simp[y.ne'];linarith
     have E:=xr (qb τ hτ) g;rw[←n];exact iMo z01
      ((φ.continuous.comp x).intervalIntegrable 0 1) (E.intervalIntegrable 0 1)
      fun t _=>F t
private lemma kB {H : E2 → ℝ} (c : Continuous H) (l : ∀ x a b, H (x + qa a b) = H x) (v : E2) :
 (∫ y in 0..1,∫ x in 0..1,H (e2 x y+v)) =∫ y in 0..1,∫ x in 0..1,H (e2 x y):=by
 have r:Continuous (fun w:ℝ×ℝ=>H (e2 w.1 w.2+e2 0 (v 1))) :=
  c.comp ((qC (n:=∞) cd1 cd2).continuous.add cc0)
 have g:∀ y:ℝ,(∫ x in 0..1,H (e2 x y+v)) =∫ x in 0..1,H (e2 x (y+v 1)):=fun y=>by
  have heq:∀ x:ℝ,e2 x y+v=e2 (x+v 0) (y+v 1):=fun x =>qf (by simp) (by simp)
  simp_rw[heq]
  have p:Periodic (fun x:ℝ=>H (e2 x (y+v 1))) 1:=fun x=>by
   simpa[qa,show e2 (x+1) (y+v 1)=e2 x (y+v 1)+e2 1 0 from
    qf (by simp) (by simp)] using l (e2 x (y+v 1)) 1 0
  have q:Continuous (fun x:ℝ=>H (e2 x (y+v 1))) :=c.comp (qC (n:=∞) cdi cd0).continuous
  rw[integral_comp_add_right (fun x=>H (e2 x (y+v 1))) (v 0),zero_add,add_comm 1 (v 0),qL q p (v 0)]
 simp_rw[g];let m:ℝ→ℝ:=fun y=>∫ x in 0..1,H (e2 x y)
 have k:Continuous m :=cPI (f:=fun y x=>H (e2 x y)) (c.comp (qC (n:=∞) cd2 cd1).continuous) 0 1
 have h:Periodic m 1:=fun y =>
  iCg fun x _=>by
   simpa[qa,show e2 x (y+1)=e2 x y+e2 0 1 from(qf (by simp) (by simp))] using l (e2 x y) 0 1
 change (∫ y in 0..1,m (y+v 1))=∫ y in 0..1,m y
 rw[integral_comp_add_right m (v 1),zero_add,add_comm 1 (v 1),qL k h (v 1)]
private lemma jq {H : E2 → ℝ} (l : Continuous H)
 (r : ∀ x a b, H (x + qa a b) = H x) (v : E2) {c : ℝ}
 (k : ∀ x : E2, c ≤ ∫ t in 0..1, H (x + t • v)) :
 c≤∫ y in 0..1,∫ x in 0..1,H (e2 x y):=by
 have g:Continuous (fun z:(ℝ×ℝ)×ℝ=>H (e2 z.1.1 z.1.2+z.2•v)) :=
  l.comp ((qC (n:=∞) (contDiff_fst.comp cd1)
   (contDiff_snd.comp cd1)).continuous.add (cf2.smul cc0))
 have q:Continuous (fun w:ℝ×ℝ=>∫ t in 0..1,H (e2 w.1 w.2+t•v)) :=cPI
   (f:=fun(w:ℝ×ℝ) (t:ℝ)=>H (e2 w.1 w.2+t•v)) g 0 1
 have h1:c≤∫ y in 0..1,∫ x in 0..1,∫ t in 0..1,H (e2 x y+t•v) :=
  (by simp:c=∫ _ in 0..1,∫ _ in 0..1,c).trans_le (xG cc0 q fun x y=>k (e2 x y))
 have h:∀ y:ℝ,(∫ x in 0..1,∫ t in 0..1,H (e2 x y+t•v)) =
  ∫ t in 0..1,∫ x in 0..1,H (e2 x y+t•v):=fun y =>
  qt (G:=fun p:ℝ×ℝ=>H (e2 p.2 y+p.1•v)) (g.comp ((cf2.prodMk cc0).prodMk cf1))
 simp_rw[h] at h1
 have m:Continuous (fun p:ℝ×ℝ=>∫ x in 0..1,H (e2 x p.2+p.1•v)) :=cPI
   (f:=fun(p:ℝ×ℝ) (x:ℝ)=>H (e2 x p.2+p.1•v))
   (g.comp ((cf2.prodMk (cf2.comp cf1)).prodMk (cf1.comp cf1))) 0 1
 rw[qt m] at h1;simp_rw[kB l r] at h1;simpa using h1
private lemma vN (τ : K) (hτ : 0 < τ.im) (a b : ℤ) : BddAbove (vj (qb τ hτ) a b) ∧
 zh (qb τ hτ) a b=qv τ (-b) a:=by
 have O:∀(m:E2→ℝ) (p:ContDiff ℝ ∞ m) (c:∀ x,0<m x) (g:∀ x k l,m (x+qa k l)=m x),
  qp (qV (qb τ hτ) m p c g) a b^2 /
   qj (qV (qb τ hτ) m p c g)≤qv τ (-b) a :=
  fun m p c g=>by
   set r:=qV (qb τ hτ) m p c g;let s:=√(τ.im*qv τ (-b) a)
   have U:s^2=τ.im*qv τ (-b) a :=sq_sqrt (mlN hτ.le (xL hτ _ _))
   have E:∀ x:E2,qp r a b ≤∫ t in 0..1,m (x+t•qa a b)*s:=fun x=>by
    let q:ℝ→E2:=fun t=>x+t•qa a b;have G:ContDiff ℝ ∞ q:=cd0.add (cdi.smul cd0)
    refine(xU r G (by simp[q])).trans_eq ?_
    rw[qT r G];refine iCg fun t _=>?_;have hd:deriv q t=qa a b:=by
     simpa[q] using(((dId t).smul_const (qa a b)).const_add x).deriv
    have X:r.inner (qd (q t)) (deriv q t) (deriv q t) =m (q t)^2*(((qa a b) 0+(qa a b) 1 * τ.re)^2 +
      ((qa a b) 1 * τ.im)^2) :=
     (xf r (q t) hd hd).trans ((qR _ p c g (q t) (qa a b) (qa a b)).trans
       (cAg (m (q t)^2 * ·) (zA τ hτ (q t) (qa a b))))
    rw[X,sqrt_mul (sqN _),sqrt_sq (c _).le];congr 1;dsimp[s];rw[v3]
    congr 1;simp[qa];field_simp[hτ.ne']
   have F:qp r a b ≤s*∫ y in 0..1,∫ x in 0..1,m (e2 x y):=by
    have h1:=jq (H:=fun z=>s*m z) (cc0.mul p.continuous)
     (fun z k l=>cAg (s * ·) (g z k l)) (qa a b)
     (fun x=>(E x).trans_eq (by simp_rw[mul_comm _ s]))
    have B:=k6 (p.continuous.comp (qC (n:=∞) cd1 cd2).continuous)
     (cc0:Continuous fun _:ℝ×ℝ=>(0:ℝ)) s 0
    simp only[zero_mul,add_zero] at B;exact h1.trans_eq B
   have N:=z3 (f:=fun w:ℝ×ℝ=>m (e2 w.1 w.2)) (w:=fun _=>(1:ℝ))
    (p.continuous.comp (qC (n:=∞) cd1 cd2).continuous)
    cc0 (fun _=>z01)
   simp only[mul_one,integral_const,sub_zero,smul_eq_mul] at N
   have S:qj r=τ.im*∫ y in 0..1,∫ x in 0..1,m (e2 x y)^2:=by
    unfold qj;have V:∀ x y:ℝ,zx r (e2 x y)=m (e2 x y)^2 * τ.im:=fun x y=>by
     rw[xh];congr 1;obtain⟨hE,hF,Y⟩:=zM τ hτ (e2 x y)
     unfold zx;rw[hE,hF,Y,
      show 1*(τ.re^2 + τ.im^2) - τ.re^2=τ.im^2 by ring,sqrt_sq hτ.le]
    simp_rw[V,mul_comm _ τ.im,iCl]
   rw[div_le_iff₀ (zd r),S];have P:qp r a b^2 ≤s^2*(∫ y in 0..1,∫ x in 0..1,m (e2 x y))^2:=by
    have:=pow_le_pow_left₀ (zf r a b) F 2;linarith
   calc qp r a b^2
   ≤s^2*(∫ y in 0..1,∫ x in 0..1,m (e2 x y))^2:=P
    _≤s^2*∫ y in 0..1,∫ x in 0..1,m (e2 x y)^2 :=
     mlL N (sqN s)
    _=qv τ (-b) a*(τ.im*∫ y in 0..1,∫ x in 0..1,m (e2 x y)^2):=by rw[U];ring
 obtain⟨hbd,Q⟩:=vt _ a b (xL hτ _ _) O;refine⟨hbd,le_antisymm Q ?_⟩;have M:=zz (qb τ hτ) a b hbd
 rw[xQ,vG,sq_sqrt (mlN hτ.le (xL hτ _ _)),mul_div_cancel_left₀ _ hτ.ne'] at M;exact M
private lemma jx (τ : K) (hτ : 0 < τ.im) (a b : ℤ) :
 zh (qb τ hτ) a b=qv τ (-b) a :=
 (vN τ hτ a b).2
private lemma kC (g : qB qr) (a b : ℤ) : BddAbove (vj g a b) := by
 obtain⟨k,P,M,aj,aa,af⟩:=kE (qb I xa) g;have m:0<P:=lLe M aj;obtain⟨V,S⟩:=vN I (by simp) a b
 refine⟨(P/k)^2*qv I (-b) a,fun _ ⟨r,l,hp,q,hR⟩=>hR ▸ ?_⟩
 set p:=qV g r l hp q;set c:=qV (qb I xa) r l hp q;have Q:qp p a b≤P*qp c a b:=by
  refine lAd fun ε hε=>?_
  obtain⟨L,⟨f,s,he,rfl⟩,hlt⟩:=eLC (⟨_,fun t:ℝ=>t•qa a b,cdi.smul cd0,by simp,rfl⟩ :
    {L:ℝ | ∃ f:ℝ→E2,ContDiff ℝ ∞ f∧f 1=f 0+qa a b ∧L=xD c (qd∘f)}.Nonempty)
   (lt_add_of_pos_right (qp c a b) (div_pos hε m))
  have Y:∀ h:qB qr,Continuous (fun t=>√(h.inner (qd (f t)) (deriv f t) (deriv f t))):=fun h =>xr h s
  have hle:qp p a b≤P*xD c (qd∘f):=by
   refine(xU p s he).trans ?_
   rw[qT p s,qT c s,←iCl];exact iMo z01 ((Y p).intervalIntegrable 0 1)
    (((Y c).intervalIntegrable 0 1).const_mul _) fun t _=>by
     have O:p.inner (qd (f t)) (deriv f t) (deriv f t) =
      r (f t)^2*g.inner (qd (f t)) (deriv f t) (deriv f t) :=
      qR g l hp q (f t) (deriv f t) (deriv f t)
     have N:c.inner (qd (f t)) (deriv f t) (deriv f t) =r (f t)^2*(qb I xa).inner
       (qd (f t)) (deriv f t) (deriv f t) :=
      qR _ l hp q (f t) (deriv f t) (deriv f t)
     rw[O,N,←sqrt_sq m.le,←sqrt_mul (sqN _)]
     exact srL (by have:=af (qd (f t)) (deriv f t);nlinarith[sqN (r (f t))])
  have:=mul_lt_mul_of_pos_left hlt m;rw[mul_add,mul_div_cancel₀ _ m.ne'] at this;linarith
 have ah:k^2*qj c≤qj p:=by
  have ab:∀ x:E2,k^2≤zx g x:=fun x=>by
   have ag:k^2≤xe g x:=by
    have h1:=aa (qd x) (e2 1 0);rw[zA I xa x (e2 1 0)] at h1;simpa[xe] using h1
   have U:k^4≤xe g x*x1 g x-xF g x^2:=by
    have hE:0<xe g x:=lLe (sq_pos_of_pos M) ag;have hv:=aa (qd x) (e2 (-xF g x/xe g x) 1)
    rw[zA I xa x _,qD g x _ _] at hv
    simp only[cons_val_zero,cons_val_one,Complex.I_re,Complex.I_im,mul_zero,add_zero,mul_one,
     one_pow] at hv
    have ac:k^2≤(xe g x*x1 g x-xF g x^2)/xe g x:=by
     have:k^2*(1^2)≤k^2*((-xF g x/xe g x)^2+1) :=mlL (by nlinarith[sqN (-xF g x/xe g x)]) (sqN _)
     refine(by linarith:k^2≤_).trans (hv.trans_eq ?_)
     field_simp[hE.ne'];ring
    have:=(le_div_iff₀ hE).mp ac;nlinarith[sqN k]
   unfold zx;rw[←sqrt_sq (sqN k)];exact srL (by simpa[show(k^2)^2=k^4 by ring] using U)
  have ad:∀ x:E2,zx (qb I xa) x=1:=fun x=>by obtain⟨hE,hF,hG⟩:=zM I xa x;unfold zx;rw[hE,hF,hG];simp
  unfold qj;dsimp only[c,p];simp_rw[xh,ad,mul_one]
  have B:Continuous (fun z:ℝ×ℝ=>e2 z.1 z.2) :=(qC (n:=∞) cd1 cd2).continuous
  have E:=k6 (F:=fun z:ℝ×ℝ=>r (e2 z.1 z.2)^2) (G:=fun _=>0)
   ((l.continuous.comp B).pow 2) cc0 (k^2) 0
  simp only[zero_mul,add_zero] at E;rw[←E];have O:Continuous (fun z:ℝ×ℝ=>k^2*r (e2 z.1 z.2)^2) :=
   cc0.mul ((l.continuous.comp B).pow 2)
  have N:Continuous (fun z:ℝ×ℝ=>r (e2 z.1 z.2)^2*zx g (e2 z.1 z.2)) :=
   ((l.continuous.comp B).pow 2).mul ((kP g).comp B)
  exact xG O N fun x y=>by simpa[mul_comm] using mlL (ab (e2 x y)) (sqN (r (e2 x y)))
 have ai:0<qj c:=zd c;have hac:0<qj p:=zd p
 have X:qp c a b^2/qj c≤qv I (-b) a :=S▸le_csSup V ⟨r,l,hp,q,rfl⟩;have ae:0≤qp p a b:=zf p a b
 calc qp p a b^2/qj p
 ≤(P*qp c a b)^2/(k^2*qj c) :=
   div_le_div₀ (sqN _) (pow_le_pow_left₀ ae Q 2) (mul_pos (sq_pos_of_pos M) ai) ah
  _=(P/k)^2*(qp c a b^2/qj c):=by ring
  _≤(P/k)^2*qv I (-b) a:=mlL X (sqN _)
private lemma vs {τ : K} (hτ : 0 < τ.im) {g : qB qr} {φ : Dif I2 I2 qr qr ∞} {K_ : ℝ} (hi : x0 φ)
 (al : kN (qb τ hτ) g φ K_) (a b : ℤ) :
 qp g a b^2≤K_*qj g*qv τ (-b) a:=by
 obtain⟨z,Ψ,p,q,r,s,B,aj,E,V,O,X,af,ae,_,_,_,_,ah⟩ :=xy φ;obtain⟨rfl,rfl,rfl,rfl⟩:=ah hi
 have P:∀ x k l,z (x+qa k l)=z x+qa k l:=by simpa[qa] using kV af ae
 have ak:=vg B E;let v:=qa a b;have am:∀ x,g.inner (qd (z x)) (fderiv ℝ z x v) (fderiv ℝ z x v) ≤
  K_*qv τ (-b) a*(zx g (z x)*|(fderiv ℝ z x).det|):=fun x=>by
  let c:E2:=e2 1 0;let m:E2:=e2 (-τ.re / τ.im) (1 / τ.im);obtain⟨hE,hF,hG⟩:=zM τ hτ x
  have hbd:=jv al (qd x) (u:=c) (v:=m) (by rw[zA τ hτ];simp[c])
   (by rw[zA τ hτ];dsimp[m];field_simp[hτ.ne'];ring)
   (by rw[qD,hE,hF,hG];dsimp[c,m];field_simp[hτ.ne'];ring) v
  have Y:∀ G F,g.inner (φ (qd x)) (mfderiv I2 I2 φ (qd x) G) (mfderiv I2 I2 φ (qd x) F) =
   g.inner (qd (z x)) (fderiv ℝ z x G) (fderiv ℝ z x F):=fun G F =>
   (cA2 (fun a b=>g.inner (φ (qd x)) a b) (ak x G) (ak x F)).trans ((fun {p q:qr} (h:p=q) (a
    b:E2)=>by subst h;rfl:∀{p q:qr},p=q→∀ a b:E2,g.inner p a b=g.inner q a b) ((E x).symm) _ _)
  dsimp only at hbd;rw[Y c c,Y m m,Y c m] at hbd;let L:=fderiv ℝ z x
  have an:(L c) 0*(L m) 1-(L c) 1*(L m) 0=L.det / τ.im:=by
   rw[show L m=(-τ.re / τ.im)•L c+(1 / τ.im)•L (e2 0 1) by
    rw[show m=(-τ.re / τ.im)•c+(1 / τ.im)•e2 0 1 from
     qf (by simp[c,m]) (by simp[c,m]),map_add,map_smul,map_smul],
    wF];dsimp only[c]
   simp only[PiLp.add_apply,pMA,smul_eq_mul];field_simp[hτ.ne'];ring
  have hJ:√(g.inner (qd (z x)) (L c) (L c)*g.inner (qd (z x)) (L m) (L m) -
   g.inner (qd (z x)) (L c) (L m)^2)=zx g (z x)*|L.det| / τ.im:=by
   rw[qD,qD,qD,show (xe g (z x)*_+xF g (z x)*_+x1 g (z x)*_)*_-_^2 =(zx g (z x)*|L.det| / τ.im)^2 by
     calc _=(xe g (z x)*x1 g (z x)-xF g (z x)^2) *
      ((L c) 0*(L m) 1-(L c) 1*(L m) 0)^2:=by ring
      _=_:=by unfold zx;rw[an,div_pow,div_pow,mul_pow,sq_sqrt (vw g _).le,sq_abs];ring,
    sqrt_sq (dvN (mlN (ky g _).le (aNn _)) hτ.le)]
  rw[Y v v,hJ,zA τ hτ,show(v 0+v 1 * τ.re)^2+(v 1 * τ.im)^2 =
   τ.im*qv τ (-b) a by rw[v3];simp[v,qa];field_simp[hτ.ne']] at hbd
  refine hbd.trans_eq ?_;field_simp[hτ.ne'];ring
 let N:E2→ℝ:=fun x=>√(g.inner (qd (z x)) (fderiv ℝ z x v) (fderiv ℝ z x v));have ab:Continuous N:=by
  obtain⟨hE,hF,hG⟩:=xg g;have hd:Continuous (fun x=>fderiv ℝ z x v):=(cAp ℝ E2 v).continuous.comp
   ((B.of_le (by simp):ContDiff ℝ 1 z).continuous_fderiv one_ne_zero)
  have h0:=(proj (0:Fin 2):E2 →L[ℝ] ℝ).continuous.comp hd
  have h1:=(proj (1:Fin 2):E2 →L[ℝ] ℝ).continuous.comp hd
  exact(Continuous.sqrt ((((hE.continuous.comp B.continuous).mul (h0.mul h0)).add
   ((hF.continuous.comp B.continuous).mul ((h0.mul h1).add (h1.mul h0)))).add
   ((hG.continuous.comp B.continuous).mul (h1.mul h1)))).congr fun x =>
    cAg sqrt (by rw[qD];rfl)
 have ao:∀ x k l,N (x+qa k l)=N x:=fun x k l=>by
  have h1:fderiv ℝ (fun y=>z (y+qa k l)) x=fderiv ℝ z (x+qa k l) :=
   ((B.differentiable qe _).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const _)).fderiv.trans (by
    ext;simp)
  have h2:fderiv ℝ (fun y=>z (y+qa k l)) x=fderiv ℝ z x:=by
   simp_rw[P _ k l];exact fderiv_add_const _
  dsimp only[N];rw[P,q5,h1.symm.trans h2]
 have ag:qp g a b≤∫ y in 0..1,∫ x in 0..1,N (e2 x y) :=
  jq ab ao v fun x=>by
   have ai:ContDiff ℝ ∞ (fun t:ℝ=>z (x+t•v)) :=B.comp (cd0.add (cdi.smul cd0))
   refine(xU g ai (by simp[v,P])).trans_eq ((qT g ai).trans (iCg fun t _=>?_))
   have hd:deriv (fun s:ℝ=>z (x+s•v)) t=fderiv ℝ z (x+t•v) v:=by
    simpa[comp_def] using((B.differentiable qe _).hasFDerivAt.comp t
     (((dId t).smul_const v).const_add x).hasFDerivAt).hasDerivAt.deriv
   exact cAg sqrt (cA2 (fun ad ac=>g.inner (qd (z (x+t•v))) ad ac) hd hd)
 let U:E2→ℝ:=fun x=>zx g (z x)*|(fderiv ℝ z x).det|
 have aa:Continuous U:=((kP g).comp B.continuous).mul (continuous_det.comp
   ((B.of_le (by simp):ContDiff ℝ 1 z).continuous_fderiv one_ne_zero)).abs
 have M:∀ x,0<U x:=fun x =>mul_pos (ky g _) (abs_pos.mpr (vM B aj O x).2)
 have S:=(qC (n:=∞) cd1 cd2).continuous
 have Q:=z3 (f:=fun w=>N (e2 w.1 w.2)/U (e2 w.1 w.2)) (w:=fun w=>U (e2 w.1 w.2))
  ((ab.comp S).div (aa.comp S) fun w=>(M _).ne') (aa.comp S) fun w=>(M _).le
 dsimp only at Q
 simp_rw[show ∀ x y,N (e2 x y)/U (e2 x y)*U (e2 x y)=N (e2 x y) from
  fun x y=>div_mul_cancel₀ _ (M _).ne',
  show ∀ x y,(N (e2 x y)/U (e2 x y))^2*U (e2 x y)=N (e2 x y)^2/U (e2 x y) from
   fun x y=>by field_simp[(M _).ne']] at Q
 rw[←vT B aj E V O X (kP g) (fun x=>(ky g x).le) (fun y k l=>by unfold zx xe xF x1;rw[q5])] at Q
 change _≤_*qj g at Q
 exact(pow_le_pow_left₀ (zf g a b) ag 2).trans (Q.trans
  ((mlR ((xG (G:=fun _=>K_*qv τ (-b) a) (((ab.comp S).pow 2).div (aa.comp S)
   fun _=>(M _).ne') (cc0 (y:=K_*qv τ (-b) a)) fun x y=>(div_le_iff₀ (M _)).mpr (by
    change N (e2 x y)^2≤_;rw[show N (e2 x y)^2=g.inner (qd (z (e2 x y))) (fderiv ℝ z (e2 x y) v)
     (fderiv ℝ z (e2 x y) v) from sq_sqrt (kQ g _ _)];exact am _)).trans_eq
    (show(∫ _ in 0..1,∫ _ in 0..1,K_*qv τ (-b) a)=K_*qv τ (-b) a by simp))
   (zd g).le).trans_eq (by ring)))
private lemma vZ {g : qB qr} {τ : K} (hτ : 0 < τ.im) (B : ze qu g (qb τ hτ) = 0) (a b : ℤ) :
 qp g a b^2≤qj g*qv τ (-b) a:=by
 have l:ze qu (qb τ hτ) g=0 :=((vz qu).2.2.1 _ _).trans B;by_contra q
 have m:qj g*qv τ (-b) a<qp g a b^2:=lt_of_not_ge q;have c:0<qj g*qv τ (-b) a:=by
  by_cases hq0:qv τ (-b) a=0
  · obtain⟨_,⟨φ,y,_,x,n,_⟩,_⟩ :=eLC (q6 qu (qb τ hτ) g)
      (show sInf _<1 by unfold ze teichmullerDist at l;linarith)
    have:=vs hτ x n a b;rw[hq0,mul_zero] at this;rw[hq0,mul_zero] at m;linarith
  · exact mul_pos (zd g) (lLN (xL hτ _ _) (nSy hq0))
 let p:=qp g a b^2/(qj g*qv τ (-b) a);have s:1<p:=(one_lt_div c).mpr m
 obtain⟨r,⟨φ,y,_,x,n,rfl⟩,hrlt⟩ :=eLC (q6 qu (qb τ hτ) g)
   (show sInf _<log p by unfold ze teichmullerDist at l;linarith[log_pos s])
 have k:y<p:=by
  have:=exp_lt_exp.mpr hrlt;rwa[exp_log (by linarith[n.1]),exp_log (by linarith)] at this
 have z:=vs hτ x n a b;have f:=mul_lt_mul_of_pos_right k c
 rw[show p*(qj g*qv τ (-b) a)=qp g a b^2 from div_mul_cancel₀ _ c.ne'] at f;linarith
private lemma jB {τ : K} (hτ : 0 < τ.im) : ∃ c>0,∀ a b:ℤ,(a≠0∨b≠0) →
  c≤√(((a:ℝ)+(b:ℝ) * τ.re)^2+((b:ℝ) * τ.im)^2):=by
 let c:=min (1/2) (τ.im/2);refine⟨c,lt_min (by norm_num) (half_pos hτ),fun a b f=>?_⟩
 by_cases hb:b=0
 · have ha:a≠0:=f.resolve_right (not_not.mpr hb)
   have h1:(1:ℝ)≤|(a:ℝ)|:=by exact_mod_cast one_le_abs ha
   rw[hb];simp only[Int.cast_zero,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sqrt_sq_eq_abs]
   exact(min_le_left _ _).trans (by linarith)
 · have h1:(1:ℝ)≤|(b:ℝ)|:=by exact_mod_cast one_le_abs hb
   have h2 : τ.im^2≤((b:ℝ) * τ.im)^2:=by
    rw[mul_pow,←sq_abs (b:ℝ)];exact le_mul_of_one_le_left (sqN _) (by nlinarith)
   refine(min_le_right _ _).trans ?_
   rw[←sqrt_sq (half_pos hτ).le];exact srL (by nlinarith[sqN ((a:ℝ)+(b:ℝ) * τ.re)])
private lemma xM {S : Type} [TpS S] [CnS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) (p q : S) :
 {L:ℝ | ∃ γ:ℝ→S,ContMDiff I1 I2 ∞ γ∧γ 0=p∧γ 1=q∧L=xD g γ}.Nonempty:=by
 obtain⟨γ,a,b,h1⟩:=za p q;exact⟨_,γ,a,b,h1,rfl⟩
private lemma vJ {τ : K} (hτ : 0 < τ.im) {g : ℝ} (s : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
  g ≤ √(((a : ℝ) + (b : ℝ) * τ.re) ^ 2 + ((b : ℝ) * τ.im) ^ 2))
 {x y : E2}
 (O : √(((y 0 - x 0) + (y 1 - x 1) * τ.re) ^ 2 + ((y 1 - x 1) * τ.im) ^ 2) ≤ g / 2) :
 ql (qb τ hτ) (qd x) (qd y) =√(((y 0-x 0)+(y 1-x 1) * τ.re)^2+((y 1-x 1) * τ.im)^2):=by
 let c:E2 →L[ℝ] K:=Complex.ofRealCLM.comp (proj 0) +
  (ContinuousLinearMap.mulLeftRight ℝ K 1 τ).comp (Complex.ofRealCLM.comp (proj 1))
 have q:∀ v,‖c v‖=√((v 0+v 1 * τ.re)^2+(v 1 * τ.im)^2):=fun v=>by
  rw[←sqrt_sq (nNg (c v)),sq_norm,normSq_apply];congr 1;simp[c,sq]
 have M:∀ p v,√((qb τ hτ).inner (qd p) v v)=‖c v‖:=fun p v=>(cAg sqrt (zA τ hτ p v)).trans (q
  v).symm
 have S:‖c (y-x)‖≤g/2:=by simpa only[q,pSA] using O
 rw[show √(((y 0-x 0)+(y 1-x 1) * τ.re)^2+((y 1-x 1) * τ.im)^2) =
  ‖c (y-x)‖ by simp only[q,pSA]]
 let f:ℝ→E2:=fun t=>x+t•(y-x);have m:ContDiff ℝ ∞ f:=cd0.add (cdi.smul cd0)
 have z:xD (qb τ hτ) (qd∘f)=‖c (y-x)‖:=(qT _ m).trans (by
  have hd:∀ t,deriv f t=y-x:=fun t=>by
   simpa[f] using(((dId t).smul_const (y-x)).const_add x).deriv
  refine(iCg fun t _=>(cAg sqrt (xf (qb τ hτ) (f t) (hd t) (hd t))).trans
   (M (f t) (y-x))).trans ?_;simp)
 refine le_antisymm (csInf_le ⟨0,fun _ ⟨_,_,_,_,Q⟩=>Q▸x9 _ _⟩
  ⟨qd∘f,zm.comp m.contMDiff,by simp[f],by simp[f],z.symm⟩)
  (le_csInf (xM _ _ _) fun _ ⟨γ,N,X,h1,Q⟩=>Q ▸ ?_)
 obtain⟨r,B,m,n⟩:=vL N x X.symm;obtain⟨k,l,G⟩:xC (r 1-y):=qh.mp ((n 1 ⟨z01,le_rfl⟩).trans h1)
 have P:Continuous (deriv r):=(B.of_le (by simp):ContDiff ℝ 1 r).continuous_deriv le_rfl
 have F:(∫ t in 0..1,c (deriv r t))=c (r 1-x):=by
  rw[iFt (fun t _=>c.hasFDerivAt.comp_hasDerivAt t (B.differentiable qe t).hasDerivAt)
   ((c.continuous.comp P).intervalIntegrable 0 1)];dsimp only[comp_apply];rw[m,←map_sub]
 have E:‖c (r 1-x)‖≤xD (qb τ hτ) γ:=by
  rw[kK _ B n];simp_rw[M];rw[←F];exact norm_integral_le_integral_norm z01
 refine le_trans ?_ E
 by_cases h0':k=0∧l=0
 · rw[show r 1=y from sub_eq_zero.mp (by rw[G,h0'.1,h0'.2];exact qf (by simp[qa]) (by simp[qa]))]
 · have U:g≤‖c (qa k l)‖:=by
    rw[q];simpa[qa] using s k l (by
     by_contra h;exact h0' ⟨not_not.mp (not_or.mp h).1,not_not.mp (not_or.mp h).2⟩)
   have V:=norm_add_le (c (r 1-x)) (c (x-y))
   rw[←map_add,show r 1-x+(x-y)=qa k l by rw[←G];abel,
    show c (x-y)=-c (y-x) by rw[←map_neg,neg_sub],norm_neg] at V
   linarith
private lemma x5 {τ₀ : K} (l : 0 < τ₀.im) {f : ℕ → qB qr}
 (aa : TendstoUniformly (fun m (pq : qr × qr) => ql (f m) pq.1 pq.2)
  (fun pq : qr × qr => ql (qb τ₀ l) pq.1 pq.2) atTop)
 {η : ℝ} (ad : 0 < η) (av : η < 1) :
 ∀ᶠ m in atTop,∀ a b:ℤ,((1-η)/(1+4*η))*qp (qb τ₀ l) a b≤qp (f m) a b:=by
 obtain⟨c,P,N⟩:=jB l;let Y:E2→K:=fun v=>(v 0:K)+(v 1:K) * τ₀;let n:E2→ℝ:=fun v=>‖Y v‖
 have B:∀ v,n v=√((v 0+v 1 * τ₀.re)^2+(v 1 * τ₀.im)^2):=fun v=>by
  dsimp only[n];rw[←sqrt_sq (nNg (Y v)),sq_norm,normSq_apply];congr 1;simp[Y,sq]
 have ae:∀ u v,n (u+v)≤n u+n v:=fun u v=>by
  dsimp only[n];rw[show Y (u+v)=Y u+Y v by simp[Y];ring];exact norm_add_le _ _
 let S:=min (c/8) (η*c);have hδ:0<S:=lt_min (by positivity) (by positivity)
 filter_upwards[tendstoUniformly_iff.mp aa S hδ] with m hm a b
 by_cases hab0:a=0∧b=0
 · rw[hab0.1,hab0.2,xQ];simp[qv,zf]
 let L0:=qp (qb τ₀ l) a b
 have ak:n (qa a b)=L0:=by rw[B,show L0=_ from xQ τ₀ l a b,v3];simp[qa];congr 1;field_simp[l.ne']
 have an:c≤L0:=by
  rw[←ak,B];simpa[qa] using N a b (by
   by_contra h;exact hab0 ⟨not_not.mp (not_or.mp h).1,not_not.mp (not_or.mp h).2⟩)
 have al:∀ p q,ql (qb τ₀ l) p q-ql (f m) p q<S:=fun p q =>
  (abs_lt.mp (by simpa[rDE] using hm (p,q))).2
 refine kX (f m) a b fun g Q ah=>?_
 let M:ℝ→ℝ:=fun t=>√((f m).inner (qd (g t)) (deriv g t) (deriv g t));have z:Continuous M:=xr (f m) Q
 have V:∀{u v},u≤v→ql (f m) (qd (g u)) (qd (g v))≤∫ t in u..v,M t :=
  fun {u v} huv=>by
   rcases eq_or_lt_of_le huv with rfl | aq;· simp[j3]
   have ac:=sub_pos.mpr aq;let O:ℝ→E2:=fun s=>g (u+s*(v-u))
   have ai:ContDiff ℝ ∞ O:=Q.comp (cd0.add (cdi.mul cd0))
   refine csInf_le ⟨0,fun _ ⟨_,_,_,_,hL⟩=>hL▸x9 _ _⟩
    ⟨qd∘O,zm.comp ai.contMDiff,by simp[O],by simp[O],((qT _ ai).trans ?_).symm⟩
   have hd:∀ s,√((f m).inner (qd (O s)) (deriv O s) (deriv O s)) =(v-u)*M (u+s*(v-u)):=fun s=>by
    have am:deriv O s=(v-u)•deriv g (u+s*(v-u)):=by
     simpa[O,comp_def,smul_eq_mul] using ((Q.differentiable qe _).hasFDerivAt.comp s
       (((dId s).mul_const (v-u)).const_add u).hasFDerivAt).hasDerivAt.deriv
    have hi:(f m).inner (qd (O s)) (deriv O s) (deriv O s) =
     (v-u)^2*(f m).inner (qd (g (u+s*(v-u)))) (deriv g (u+s*(v-u)))
      (deriv g (u+s*(v-u))):=(xf (f m) (O s) am am).trans
     (by
      let p:=g (u+s*(v-u));let w:=deriv g (u+s*(v-u))
      exact(qD (f m) p ((v-u)•w) ((v-u)•w)).trans ((show _=(v-u)^2*(xe (f m) p*(w 0*w 0) +
       xF (f m) p*(w 0*w 1+w 1*w 0)+x1 (f m) p*(w 1*w 1)) by simp only[pMA,smul_eq_mul];ring).trans
       (cAg ((v-u)^2 * ·) (qD (f m) p w w).symm)))
    dsimp only[M];rw[hi,sqrt_mul (sqN _),sqrt_sq ac.le]
   simp_rw[hd,show ∀ s,u+s*(v-u)=(v-u)*s+u from fun _=>by ring]
   rw[iCl,integral_comp_mul_add M ac.ne'];simp[mul_inv_cancel_left₀ ac.ne']
 have E:∀{u v},u≤v→(∫ t in u..v,M t)≤c/4 →
  n (g v-g u)≤(∫ t in u..v,M t)+S:=fun {u v} huv hle=>by
  have aj:Continuous (fun w=>n (g w-g u)):=by
   have hc:Continuous (fun w=>g w-g u):=Q.continuous.sub cc0
   exact(Continuous.add (continuous_ofReal.comp
    ((proj (0:Fin 2):E2 →L[ℝ] ℝ).continuous.comp hc))
    ((continuous_ofReal.comp ((proj (1:Fin 2):E2 →L[ℝ] ℝ).continuous.comp hc)).mul
     cc0)).norm
  have ag:∀ w∈Icc u v,n (g w-g u)≤c/2→n (g w-g u)<c/2 :=
   fun w hw ao=>by
    have h1:ql (f m) (qd (g u)) (qd (g w))≤c/4:=(V hw.1).trans (by
     rw[←iAj (z.intervalIntegrable u w) (z.intervalIntegrable w v)] at hle
     have hnn:0≤∫ t in w..v,M t:=iNn hw.2 fun t _=>srN _
     linarith)
    have h3:ql (qb τ₀ l) (qd (g u)) (qd (g w))=n (g w-g u) :=
     (vJ l N (by simpa only[B,pSA] using ao)).trans (by simp only[B,pSA])
    linarith[al (qd (g u)) (qd (g w)),show S≤c/8 from min_le_left _ _]
  have ap:n (g v-g u)<c/2 :=(isPreconnected_Icc.subset_left_of_subset_union (isOpen_lt aj cc0)
    (isOpen_lt cc0 aj) (disjoint_left.mpr fun w (ha:n _<c/2) (hb:c/2<n _)=>not_lt.mpr ha.le hb)
    (fun w hw=>lt_or_gt_of_ne fun he=>(ag w hw he.le).ne he)
    ⟨u,⟨le_rfl,huv⟩,by simp[n,Y,P]⟩) ⟨huv,le_rfl⟩
  have heq:ql (qb τ₀ l) (qd (g u)) (qd (g v))=n (g v-g u) :=
   (vJ l N (by simpa only[B,pSA] using ap.le)).trans
    (by simp only[B,pSA]);linarith[V huv,al (qd (g u)) (qd (g v))]
 let F:ℝ→ℝ:=fun u=>∫ t in (0:ℝ)..u,M t
 have au:Continuous F:=continuous_primitive (fun x y=>z.intervalIntegrable x y) 0
 have r:∀ u v,F v-F u=∫ t in u..v,M t:=fun u v=>by
  dsimp[F];rw[←iAj (z.intervalIntegrable 0 u) (z.intervalIntegrable u v)];ring
 have ab:∀ k:ℕ,∀ u∈Icc (0:ℝ) 1,F 1-F u≤(k+1:ℝ)*(c/4) →n (g 1-g u)≤F 1-F u+(k+1:ℝ)*S:=fun k=>by
  induction k with
  | zero=>intro u hu h;simpa[←r] using E hu.2 (by simpa[←r] using h)
  | succ k ih =>
    intro u hu h;push_cast at h ⊢
    by_cases hs:F 1-F u≤c/4
    · have h1:=E hu.2 (by rwa[←r]);rw[←r] at h1;linarith[show(0:ℝ)≤(k+1:ℝ)*S by positivity]
    · obtain⟨v,hv,ar⟩:=intermediate_value_Icc hu.2 au.continuousOn
       (show F u+c/4∈Icc (F u) (F 1) from⟨by linarith,by linarith⟩)
      have h1:=E hv.1 (by rw[←r,ar];linarith)
      have ht:=ae (g 1-g v) (g v-g u);rw[sub_add_sub_cancel] at ht;rw[←r] at h1
      linarith[ih v ⟨hu.1.trans hv.1,hv.2⟩ (by linarith)]
 let L:=xD (f m) (qd∘g);have hL0:0≤L:=x9 _ _;let K_:=⌊4*L/c⌋₊
 have X:F 1-F 0=L:=by simp[F,M,L,qT (f m) Q]
 have af:=ab K_ 0 ⟨le_rfl,z01⟩ (by
  rw[X];have:4*L/c<(K_+1:ℝ):=by exact_mod_cast Nat.lt_floor_add_one (4*L/c)
  linarith[(div_lt_iff₀ P).mp this])
 rw[X,ah,add_sub_cancel_left,ak] at af;have U:S≤η*c:=min_le_right _ _
 have h1:(K_:ℝ)*S≤4*η*L:=(mul_le_mul (Nat.floor_le (by positivity)) U
  hδ.le (by positivity)).trans_eq (by field_simp[P.ne'])
 rw[div_mul_eq_mul_div,div_le_iff₀ (by linarith)];linarith[U.trans (mlL an ad.le)]
private lemma wX {τ₀ : K} (g : 0 < τ₀.im) {k : ℕ → qB qr} {τSeq : ℕ → K} (hτ : ∀ m, 0 < (τSeq m).im)
 (p : ∀ m, ze qu (k m) (qb (τSeq m) (hτ m)) = 0)
 (hd : TendstoUniformly (fun m (O : qr × qr) => ql (k m) O.1 O.2)
  (fun O : qr × qr => ql (qb τ₀ g) O.1 O.2) atTop) :
 (∀ n>0,∀ᶠ m in atTop,qj (qb τ₀ g)-n≤qj (k m)) ∧
 (∀ r:ℝ,1≤r →(∀ z>0,∀ᶠ m in atTop,qj (k m)≤(r+z)*qj (qb τ₀ g)) →∀ n>0,∀ᶠ m in atTop,
   ze qu (k m) (qb τ₀ g)≤(1/2)*log r+n ∧
   xJ (τSeq m) τ₀≤log r+2*n) ∧
 (Tendsto (fun m=>qj (k m)) atTop (𝓝 (qj (qb τ₀ g))) →
  Tendsto (fun m=>ze qu (k m) (qb τ₀ g)) atTop (𝓝 0) ∧
  Tendsto (fun m=>zr qu (k m) (qb τ₀ g)) atTop (𝓝 0) ∧
  Tendsto τSeq atTop (𝓝 τ₀)):=by
 have s:∀{l:ℝ},0<l→l<1→∀ᶠ m in atTop,exp (xJ (τSeq m) τ₀) ≤
  ((1+4*l)/(1-l))^2*(qj (k m) / τ₀.im):=fun {l} q hη1=>by
  filter_upwards[x5 g hd q hη1] with m B
  refine(kg (hτ m) g _).mp fun a b=>?_
  have h2:=(pow_le_pow_left₀ (mlN (dvN (by linarith) (by linarith)) (zf _ _ _)) (B b (-a)) 2).trans
   (vZ (hτ m) (p m) b (-a))
  rw[mul_pow,xQ,cast_neg,neg_neg,sq_sqrt (mlN g.le (xL g a b))] at h2;have h1:0<1-l:=by linarith
  have h4:0<1+4*l:=by linarith
  rw[div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos h4)] at h2
  have h3:(1-l)^2*(τ₀.im*qv τ₀ a b)≤(1+4*l)^2*(qj (k m)*qv (τSeq m) a b):=by linarith
  rw[div_pow,div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (sq_pos_of_pos h1) g)]
  linarith
 have F:∀ n>0,∀ᶠ m in atTop,qj (qb τ₀ g)-n≤qj (k m):=fun n hε=>by
  rw[vG];let l:=min (1/2) (n/(12 * τ₀.im));have q:0<l:=lt_min (by norm_num) (by positivity)
  have Y:l≤1/2:=min_le_left _ _;filter_upwards[s q (by linarith)] with m B
  have h1:=(one_le_exp (x4 (hτ m) g)).trans B;have V:0<1-l:=by linarith
  have X:(1-l)^2 * τ₀.im≤(1+4*l)^2*qj (k m):=by
   rw[div_pow,div_mul_div_comm,le_div_iff₀ (mul_pos (sq_pos_of_pos V) g)] at h1;linarith
  have h3:(1-12*l) * τ₀.im≤qj (k m):=by
   have hq:(1-12*l)*(1+4*l)^2≤(1-l)^2:=by nlinarith[sqN l,mlN q.le (sqN l)]
   exact le_of_mul_le_mul_left ((by
    linarith[mlR hq g.le] :
    (1+4*l)^2*((1-12*l) * τ₀.im)≤(1-l)^2 * τ₀.im).trans X) (by positivity)
  have h5:12*l * τ₀.im≤n:=(mlR (mlL
   (min_le_right _ _) (by norm_num)) g.le).trans_eq (by field_simp[g.ne'])
  linarith
 have hbd:∀ r:ℝ,1≤r →(∀ z>0,∀ᶠ m in atTop,qj (k m)≤(r+z)*qj (qb τ₀ g)) →
  ∀ n>0,∀ᶠ m in atTop,ze qu (k m) (qb τ₀ g)≤(1/2)*log r+n ∧
   xJ (τSeq m) τ₀≤log r+2*n:=fun r hΛ G n hε=>by
  let c:=exp (n/2);have y:1<c:=one_lt_exp_iff.mpr (half_pos hε);let l:=min (1/2) ((c-1)/(c+4))
  have S:(1+4*l)/(1-l)≤c:=(div_le_iff₀ (by linarith[min_le_left (1/2) ((c-1)/(c+4))])).mpr
   (by linarith[(le_div_iff₀ (by linarith:0<c+4)).mp (min_le_right (1/2) ((c-1)/(c+4)))])
  have hl0:0<l:=lt_min (by norm_num) (by positivity);have hl2:l≤1/2:=min_le_left _ _
  filter_upwards[s hl0 (by linarith),
   G (r*(exp n-1)) (mul_pos (by linarith) (sub_pos.mpr (one_lt_exp_iff.mpr hε)))]
   with m B hcm
  rw[vG] at hcm
  have hh:xJ (τSeq m) τ₀≤log r+2*n:=exp_le_exp.mp (B.trans
   ((mul_le_mul (pow_le_pow_left₀ (dvN (by linarith) (by linarith)) S 2)
    ((div_le_iff₀ g).mpr (show qj (k m)≤r*exp n*τ₀.im by linarith))
    (dvN (zd _).le g.le) (sqN c)).trans_eq (by
     dsimp only[c];rw[←exp_nat_mul,exp_add,exp_log (by linarith),mul_left_comm,
      ←exp_add,show(2:ℕ)*(n/2)+n=2*n by push_cast;ring,mul_comm])))
  have P:=(vz qu).2.2.2 (k m) (qb (τSeq m) (hτ m)) (qb τ₀ g)
  rw[p m,zero_add,k5] at P;exact⟨by linarith,hh⟩
 refine⟨F,hbd,fun E=>?_⟩
 have y:∀ z>0,∀ᶠ m in atTop,qj (k m)≤(1+z)*qj (qb τ₀ g) :=
  fun z hδ=>(E.eventually (gt_mem_nhds (by
   linarith[mul_pos hδ (zd (qb τ₀ g))] :
   qj (qb τ₀ g)<(1+z)*qj (qb τ₀ g)))).mono fun _=>le_of_lt
 have N:∀{f:ℕ→ℝ},(∀ m,0≤f m)→(∀ n>0,∀ᶠ m in atTop,f m<n)→Tendsto f atTop (𝓝 0) :=
  fun h0 hf=>Metric.tendsto_atTop.mpr fun n hε=>eventually_atTop.mp ((hf n hε).mono
   fun m B=>by rwa[rDE,sub_zero,abs_of_nonneg (h0 m)])
 have M:=N (fun _=>(vz qu).2.1 _ _) fun n hε =>
  (hbd 1 le_rfl y (n/2) (half_pos hε)).mono fun _ h=>by rw[log_one] at h;linarith[h.1]
 have Q:=N (fun m=>x4 (hτ m) g) fun n hε =>
  (hbd 1 le_rfl y (n/4) (by positivity)).mono fun _ h=>by rw[log_one] at h;linarith[h.2]
 refine⟨M,squeeze_zero (fun _=>zW _ _ _) (fun _=>zy _ _ _) M,
  Metric.tendsto_atTop.mpr fun n hε=>eventually_atTop.mp ?_⟩
 let l:=min 1 (n^2/(16 * τ₀.im^2))
 have x:Tendsto (fun m=>exp (xJ (τSeq m) τ₀)) atTop (𝓝 (exp 0)) :=(continuous_exp.tendsto 0).comp Q
 rw[exp_zero] at x;have q:0<l:=lt_min z1p (by positivity)
 filter_upwards[x.eventually (gt_mem_nhds (show (1:ℝ)<1+l by linarith))] with m B
 have hX:z6 (τSeq m) τ₀-1<l:=by have:=jC (hτ m) g;linarith[srN (z6 (τSeq m) τ₀^2-1)]
 have U:‖τSeq m - τ₀‖ ^ 2=2*(τSeq m).im * τ₀.im*(z6 (τSeq m) τ₀-1):=by
  rw[sq_norm,normSq_apply];unfold z6 hyperbolicArg;field_simp[(hτ m).ne',g.ne'];simp[sq];ring
 have h2:((τSeq m).im - τ₀.im)^2≤2*(τSeq m).im * τ₀.im:=by
  have:=mlL (hX.le.trans (min_le_left _ _)) (mlN (mlN zero_le_two (hτ m).le) g.le)
  have hn:‖τSeq m - τ₀‖ ^ 2=((τSeq m).re - τ₀.re)^2+((τSeq m).im - τ₀.im)^2:=by
   rw[sq_norm,normSq_apply];simp[sq]
  linarith[sqN ((τSeq m).re - τ₀.re)]
 have him:(τSeq m).im≤6 * τ₀.im:=by by_contra hg;nlinarith[hτ m,sq_pos_of_pos g]
 have hsq:‖τSeq m - τ₀‖ ^ 2<n^2:=by
  have hle:‖τSeq m - τ₀‖ ^ 2≤12 * τ₀.im^2*l:=U.trans_le
   (mul_le_mul (by nlinarith) hX.le (sub_nonneg.mpr (vr (hτ m) g)) (by positivity))
  have h3:12 * τ₀.im^2*l≤3/4*n^2 :=(mlL (min_le_right _ _) (by positivity)).trans_eq
    (by field_simp[g.ne'];ring)
  linarith[sq_pos_of_pos hε]
 rw[Complex.dist_eq];nlinarith[nNg (τSeq m - τ₀)]
private def zt (A : ℝ) (f : 1 ≤ A) (m : ℕ) (c : 5 ≤ m) : qB qr :=
 let hb:=z9 f c
 k8 (fun x=>q7 A m (x 0) (x 1)^2) (fun _=>0) (fun _=>1) ((hb.2.1.comp ((qc 0).prodMk (qc 1))).pow 2)
  cd0 cd0
  (fun x a b=>by dsimp;simp only[qa,cons_val_zero,cons_val_one,hb.2.2.2.1])
  (fun _ _ _=>rfl) (fun _ _ _=>rfl)
  (fun x=>by
   have h1:0<q7 A m (x 0) (x 1) :=lLe z1p (hb.2.2.2.2.1 (x 0) (x 1)).1
   exact⟨sq_pos_of_pos h1,by simp[sq_pos_of_pos h1]⟩)
private lemma zT {A : ℝ} (b : 1 ≤ A) {m : ℕ} (a : 5 ≤ m) (x : E2) :
 xe (zt A b m a) x=q7 A m (x 0) (x 1)^2 ∧
 xF (zt A b m a) x=0∧x1 (zt A b m a) x=1 :=
 ⟨by
  change (qM (q7 A m (x 0) (x 1)^2) 0 1 (e2 1 0)) (e2 1 0)=_;simp[qM],
  by change (qM (q7 A m (x 0) (x 1)^2) 0 1 (e2 1 0)) (e2 0 1)=0;simp[qM],
  by change (qM (q7 A m (x 0) (x 1)^2) 0 1 (e2 0 1)) (e2 0 1)=1;simp[qM]⟩
private lemma vq {A : ℝ} (g : 1 ≤ A) {m : ℕ} (b : 5 ≤ m) (p q : qr) :
 ql qn p q≤ql (zt A g m b) p q ∧ql (zt A g m b) p q≤ql qn p q+3/(m:ℝ):=by
 obtain⟨_,h,_,_,hbd,c,a⟩:=z9 g b;have f:=zT g b;have r:(0:ℝ)+3/(m:ℝ)=3/(m:ℝ):=zero_add _
 exact r▸vU (gm:=zt A g m b) (δ:=0) b le_rfl (h.continuous.comp ((qN 0).prodMk (qN 1)))
  (fun z=>(hbd (z 0) (z 1)).1)
  (fun x u=>by
   obtain⟨hE,n,l⟩:=f x;rw[qD,hE,n,l];simp only[comp_apply,zero_mul,one_mul,add_zero,sq])
  (fun z k=>by dsimp only[comp_apply];rw[c (z 0) (z 1) (k (round (z 0))),add_zero])
  a p q
private lemma jF {A : ℝ} (r : 1 ≤ A) (m : ℕ) : A/(1+2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3) ≤
  ∫ s in 0..1,(∫ w in 0..1,(q7 A (m+5) s w)⁻¹)⁻¹:=by
 set M:=m+5;obtain⟨c,a,_,_,hbd,_,_⟩:=z9 r (show 5≤M by omega)
 obtain⟨p,_,b,_⟩:=xB r (show 5≤M by omega)
 let D:ℝ:=1+2*(1+(A-1)*(M:ℝ))/(M:ℝ)^3;have q:0<D:=by dsimp[D];positivity
 have k:∀ s:ℝ,qZ A M s/D≤(∫ w in 0..1,(q7 A M s w)⁻¹)⁻¹:=fun s=>by
  have g:0<qZ A M s:=by linarith[(hbd s 0).1,(hbd s 0).2.1]
  have l:0<∫ w in 0..1,(q7 A M s w)⁻¹ :=integral_pos z1p
    ((a.continuous.comp (prodMk_right s)).inv₀
     fun w=>(lLe z1p (hbd s w).1).ne').continuousOn
    (fun w _=>inv_nonneg.mpr (le_trans z01 (hbd s w).1))
    ⟨0,⟨le_rfl,z01⟩,inv_pos.mpr (by linarith[(hbd s 0).1])⟩
  rw[le_inv_comm₀ (div_pos g q) l,inv_div];refine(b s).trans ?_
  have h:2/(M:ℝ)^3 ≤2*(1+(A-1)*(M:ℝ))/(M:ℝ)^3*(qZ A M s)⁻¹:=by
   rw[le_mul_inv_iff₀ g,div_mul_eq_mul_div];exact dlR (by linarith[(hbd s 0).2.2]) (by positivity)
  have x:D/qZ A M s=(qZ A M s)⁻¹ +2*(1+(A-1)*(M:ℝ))/(M:ℝ)^3*(qZ A M s)⁻¹:=by dsimp only[D];ring
  rw[x];linarith
 have n:Continuous (fun s:ℝ=>(∫ w in 0..1,(q7 A (m+5) s w)⁻¹)⁻¹) :=(cPI
   (f:=fun s w=>(q7 A (m+5) s w)⁻¹)
   (a.continuous.inv₀ fun z=>(lLe z1p (hbd z.1 z.2).1).ne')
   0 1).inv₀ fun s =>
   (integral_pos z1p ((a.continuous.comp (prodMk_right s)).inv₀
     fun w=>(lLe z1p (hbd s w).1).ne').continuousOn
    (fun w _=>inv_nonneg.mpr (le_trans z01 (hbd s w).1))
    ⟨0,⟨le_rfl,z01⟩,inv_pos.mpr (lLe z1p (hbd s 0).1)⟩).ne'
 exact(by
  rw[integral_div,p] :
  (∫ s in 0..1,qZ A M s/D)=A/D).symm.trans_le
  (iMo z01 ((c.continuous.div_const D).intervalIntegrable 0 1)
   (n.intervalIntegrable 0 1) fun s _=>k s)
private lemma kM {A : ℝ} (x : 1 ≤ A) (m : ℕ) :
 ∃ U:ℝ→ℝ,ContDiff ℝ ∞ U∧(∀ s,HasDerivAt U (qZ A (m+5) s/A) s) ∧(∀(s:ℝ) (k:ℤ),U (s+k)=U s+k):=by
 have p:0<A:=by linarith
 obtain⟨a,_,g,_,_,_,_⟩:=z9 x (show 5≤m+5 by omega);obtain⟨l,_,_,_⟩:=xB x (show 5≤m+5 by omega)
 let b:=a.continuous.div_const A;let U:ℝ→ℝ:=fun s=>∫ r in (0:ℝ)..s,qZ A (m+5) r/A
 have hd:∀ s:ℝ,HasDerivAt U (qZ A (m+5) s/A) s:=fun s =>iHD (b.intervalIntegrable 0 s)
   (b.stronglyMeasurableAtFilter _ _) b.continuousAt
 have f:∀ s:ℝ,U (s+1)=U s+1:=fun s=>by
  dsimp only[U]
  rw[←iAj (b.intervalIntegrable 0 s) (b.intervalIntegrable s (s+1)),
   qL b (fun r=>cAg (· / A) (g r)) s]
  have h1:(∫ r in 0..1,qZ A (m+5) r/A)=1:=by rw[integral_div,l,div_self p.ne']
  rw[h1]
 have c:ContDiff ℝ ∞ U:=contDiff_infty.mpr fun k=>by
  cases k with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ U from fun s=>(hd s).differentiableAt).continuous
  | succ k =>
    exact(contDiff_succ_iff_deriv (n:=(k:ℕ∞))).mpr ⟨fun s=>(hd s).differentiableAt,by simp,by
      rw[show deriv U=fun s=>qZ A (m+5) s/A from funext fun s=>(hd s).deriv]
      exact(a.div_const A).of_le (WithTop.coe_le_coe.mpr le_top)⟩
 refine⟨U,c,hd,fun s k=>?_⟩
 induction k using induction_on with
 | zero=>simp
 | succ n q =>
   rw[show s+((n:ℤ)+1:ℤ)=(s+(n:ℤ))+1 by push_cast;ring,f,q];push_cast;ring
 | pred n q =>
   have h:=f (s+(-(n:ℤ)-1:ℤ));rw[show s+(-(n:ℤ)-1:ℤ)+1=s+(-(n:ℤ):ℤ) by push_cast;ring,q] at h
   push_cast at h ⊢;linarith
private lemma jG (A : ℝ) : Tendsto (fun m:ℕ=>((m+5:ℕ):ℝ)⁻¹) atTop (𝓝 0) ∧ Tendsto (fun m:ℕ =>
  2*(1+(A-1)*((m+5:ℕ):ℝ))^2/((m+5:ℕ):ℝ)^3) atTop (𝓝 0) ∧
 Tendsto (fun m:ℕ =>
  A/(1+2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3)) atTop (𝓝 A):=by
 have a:Tendsto (fun m:ℕ=>((m+5:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tAN 5))
 have h1:Tendsto (fun m:ℕ =>
  2*(1+(A-1)*((m+5:ℕ):ℝ))^2/((m+5:ℕ):ℝ)^3) atTop (𝓝 0):=by
  have he:(fun m:ℕ=>2*(1+(A-1)*((m+5:ℕ):ℝ))^2/((m+5:ℕ):ℝ)^3) =
   fun m=>2*(((m+5:ℕ):ℝ)⁻¹+(A-1))^2*((m+5:ℕ):ℝ)⁻¹:=funext fun m=>by
   have b:(0:ℝ)<((m+5:ℕ):ℝ):=cast_pos.mpr (by omega);field_simp[b.ne']
  rw[he];simpa using(tcN.mul ((a.add tcN).pow 2)).mul a
 have h2:Tendsto (fun m:ℕ =>
  2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3) atTop (𝓝 0):=by
  have he:(fun m:ℕ=>2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3) =
   fun m=>2*(((m+5:ℕ):ℝ)⁻¹+(A-1))*((m+5:ℕ):ℝ)⁻¹^2:=funext fun m=>by
   have b:(0:ℝ)<((m+5:ℕ):ℝ):=cast_pos.mpr (by omega);field_simp[b.ne']
  rw[he];simpa using(tcN.mul (a.add tcN)).mul (a.pow 2)
 have h3:Tendsto (fun m:ℕ=>A/(1 +2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3)) atTop (𝓝 (A/(1+0))) :=
  Tendsto.div tcN (tcN.add h2) (by norm_num)
 rw[add_zero,div_one] at h3;exact⟨a,h1,h3⟩
private lemma k2 {A : ℝ} (G : 1 ≤ A) (m : ℕ) (a b : ℤ) (hb : b ≠ 0) :
 let M:ℕ:=m+5
 A/(1+2*(1+(A-1)*(M:ℝ))/(M:ℝ)^3) ≤
  zI (zt A G M (by omega)) a b:=by
 intro M;have hM:5≤M:=by omega
 obtain⟨_,c,_,_,hbd,_,_⟩:=z9 G hM;have g:=zT G hM;have k:=jF G m
 change _≤∫ s in 0..1,(∫ w in 0..1,(q7 A M s w)⁻¹)⁻¹ at k
 generalize zt A G M _=gm at g ⊢
 generalize q7 A M=bf at c hbd g k ⊢
 refine k.trans (kf gm a b fun u hu _ h2=>?_)
 have F:=(qC (n:=∞) cd1 cd2).continuous
 have r:Continuous (fun z:ℝ×ℝ=>fderiv ℝ u (e2 z.1 z.2) (e2 0 1)) :=
  (cAp ℝ ℝ (e2 0 1)).continuous.comp
   (((hu.of_le (by simp):ContDiff ℝ 1 u).continuous_fderiv one_ne_zero).comp F)
 have l:Continuous (fun z:ℝ×ℝ=>bf z.1 z.2*(fderiv ℝ u (e2 z.1 z.2) (e2 0 1))^2) :=
  c.continuous.mul (r.pow 2)
 have p:∀ x:ℝ,(∫ y in 0..1,(bf x y)⁻¹)⁻¹ ≤
  ∫ y in 0..1,bf x y*(fderiv ℝ u (e2 x y) (e2 0 1))^2:=fun x=>by
  have O:Continuous (fun y=>bf x y):=c.continuous.comp (prodMk_right x)
  have h:Continuous (fun y=>fderiv ℝ u (e2 x y) (e2 0 1)):=r.comp (prodMk_right x)
  have E:=zP O h fun y=>lLe z1p (hbd x y).1
  have q:(∫ y in 0..1,fderiv ℝ u (e2 x y) (e2 0 1))=(b:ℝ):=by
   rw[iFt (fun y _=>by
    simpa[comp_def] using((hu.differentiable qe (e2 x y)).hasFDerivAt.comp y (z7 x y)).hasDerivAt)
    (h.intervalIntegrable 0 1)]
   have V:=h2 (e2 x 0);rw[show e2 x 0+e2 0 1=e2 x 1 from qf (by simp) (by simp)] at V;linarith
  have X:0<∫ y in 0..1,(bf x y)⁻¹:=integral_pos z1p
   ((c.continuous.comp (prodMk_right x)).inv₀ fun y=>(lLe z1p (hbd x y).1).ne').continuousOn
   (fun y _=>inv_nonneg.mpr (le_trans z01 (hbd x y).1))
   ⟨0,⟨le_rfl,z01⟩,inv_pos.mpr (lLe z1p (hbd x 0).1)⟩
  have P:(1:ℝ)≤(b:ℝ)^2:=by
   have:(1:ℝ)≤|(b:ℝ)|:=by exact_mod_cast one_le_abs hb
   nlinarith[sq_abs (b:ℝ)]
  simpa only[one_div] using(div_le_iff₀' X).mpr (P.trans (by rw[mul_comm,q] at E;exact E))
 have N:Continuous (fun s:ℝ=>(∫ w in 0..1,(bf s w)⁻¹)⁻¹) :=(cPI (f:=fun s w=>(bf s w)⁻¹)
   (c.continuous.inv₀ fun z=>(lLe z1p (hbd z.1 z.2).1).ne') 0 1).inv₀
   fun s=>(integral_pos z1p ((c.continuous.comp (prodMk_right s)).inv₀
     fun w=>(lLe z1p (hbd s w).1).ne').continuousOn
    (fun w _=>inv_nonneg.mpr (le_trans z01 (hbd s w).1))
    ⟨0,⟨le_rfl,z01⟩,inv_pos.mpr (lLe z1p (hbd s 0).1)⟩).ne'
 refine(iMo z01 (N.intervalIntegrable 0 1) ((cPI
   (f:=fun x y=>bf x y*(fderiv ℝ u (e2 x y) (e2 0 1))^2) l 0 1).intervalIntegrable 0 1)
  fun x _=>p x).trans ?_
 rw[←qt l];refine xG l ((zq gm hu).comp F) fun x y=>?_
 obtain⟨U,S,Q⟩:=g (e2 x y);have B:0<bf x y:=lLe z1p (hbd x y).1
 dsimp only[comp_apply,q2];rw[U,S,Q];simp only[cons_val_zero,cons_val_one]
 rw[show √(bf x y^2*1-0^2)=bf x y by simp[sqrt_sq B.le],le_div_iff₀ B]
 linarith[sqN (fderiv ℝ u (e2 x y) (e2 1 0))]
private lemma vk {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (c : HasDerivAt g b t) :
 HasDerivAt (fun s=>e2 (f s) (g s)) (e2 a b) t:=by
 have heq:(fun s=>e2 (f s) (g s))=fun s=>f s•e2 1 0+g s•e2 0 1 :=
  funext fun s=>qf (by simp) (by simp)
 rw[heq,show e2 a b=a•e2 1 0+b•e2 0 1 from qf (by simp) (by simp)]
 exact(hf.smul_const (e2 1 0)).add (c.smul_const (e2 0 1))
private lemma kU {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (a : ∀ z, 0 < f z) :
 ContDiff ℝ ∞ (fun z=>√(f z)):=by
 let b:OPH ℝ ℝ :={
   toFun:=fun y=>y^2
   invFun:=sqrt
   source:=Ioi 0
   target:=Ioi 0
   map_source':=fun y c=>show 0<y^2 from sq_pos_of_pos c
   map_target':=fun _ c=>sqrt_pos.mpr c
   left_inv':=fun _ c=>sqrt_sq (le_of_lt c)
   right_inv':=fun _ c=>sq_sqrt (le_of_lt c)
   open_source:=isOpen_Ioi
   open_target:=isOpen_Ioi
   continuousOn_toFun:=(continuous_pow 2).continuousOn
   continuousOn_invFun:=Real.continuous_sqrt.continuousOn }
 refine contDiff_iff_contDiffAt.mpr fun z=>?_
 have hr:0<√(f z):=sqrt_pos.mpr (a z);have hd:HasDerivAt b (2*√(f z)) (b.symm (f z)):=by
  change HasDerivAt (fun y:ℝ=>y^2) (2*√(f z)) (√(f z));simpa using hasDerivAt_pow 2 (√(f z))
 exact(b.contDiffAt_symm_deriv (by positivity) (a z) hd (contDiffAt_id.pow 2)).comp z hf.contDiffAt
private lemma j7 {A : ℝ} (hA : 1 ≤ A) (a b : ℤ) :
 Tendsto (fun m=>zh (zt A hA (m+5) (by omega)) a b) atTop (𝓝 (A*(a:ℝ)^2+(b:ℝ)^2/A)):=by
 let V:ℕ→qB qr:=fun m=>zt A hA (m+5) (by omega);have ag:0<A:=by linarith
 obtain⟨ah,aa,ab⟩:=jG A;have ae:=(qC (n:=∞) cd1 cd2).continuous
 have aj:∀ m x,zx (V m) x=q7 A (m+5) (x 0) (x 1):=fun m x=>by
  obtain⟨hE,hF,hG⟩:=zT hA (show 5≤m+5 by omega) x;unfold zx;rw[hE,hF,hG]
  simp[sqrt_sq (le_trans z01 ((z9 hA (show 5≤m+5 by omega)).2.2.2.2.1 (x 0) (x 1)).1)]
 let Q0:=A*(a:ℝ)^2+(b:ℝ)^2/A
 let Qhi:ℕ→ℝ:=fun m =>if a=0 then (b:ℝ)^2 *(A/(1+2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3))⁻¹
  else A*(a:ℝ)^2+((b:ℝ)^2/A^2) *(A+2*(1+(A-1)*((m+5:ℕ):ℝ))^2/((m+5:ℕ):ℝ)^3)
 have ar:∀ m,zh (V m) a b≤Qhi m:=fun m=>by
  set M:=m+5;obtain⟨Q,P,au,hp,hbd,_,_⟩:=z9 hA (show 5≤M by omega)
  obtain⟨_,hI,_,ac⟩:=xB hA (show 5≤M by omega);have ay:(∫ y in 0..1,∫ x in 0..1,q7 A M x y)≤A:=by
   rw[hI];linarith[show 0≤(A-1)*zK/(M:ℝ)^4 from
    dvN (mlN (by linarith) (by linarith[xj.1])) (by positivity)]
  refine(vt (V m) a b (by dsimp[Qhi];split_ifs<;>positivity) fun Y O g r=>?_).2
  set h:=qV (V m) Y O g r;let W_:ℝ×ℝ→ℝ:=fun z=>Y (e2 z.1 z.2)^2*q7 A M z.1 z.2
  have ax:∀ z,0<W_ z:=fun z =>mul_pos (sq_pos_of_pos (g _)) (lLe z1p (hbd z.1 z.2).1)
  have ai:Continuous W_:=((O.continuous.comp ae).pow 2).mul P.continuous
  have aw:qj h=∫ y in 0..1,∫ x in 0..1,W_ (x,y) :=
   iCg fun y _=>iCg fun x _=>by dsimp only[h,W_,M];rw[xh,aj,wc,w9]
  rw[div_le_iff₀ (zd h),aw]
  by_cases ha0:a=0
  · simp only[Qhi,if_pos ha0];let iw:ℝ→ℝ:=fun x=>∫ y in 0..1,(q7 A M x y)⁻¹
    have ak:∀ x,0 < iw x:=fun x=>integral_pos z1p ((P.continuous.comp (prodMk_right x)).inv₀
      fun y=>(lLe z1p (hbd x y).1).ne').continuousOn
     (fun y _=>inv_nonneg.mpr (le_trans z01 (hbd x y).1))
     ⟨0,⟨le_rfl,z01⟩,inv_pos.mpr (lLe z1p (hbd x 0).1)⟩
    have a0:Continuous (fun x=>(iw x)⁻¹) :=(cPI (f:=fun x y=>(q7 A M x y)⁻¹)
      (P.continuous.inv₀ fun z=>(lLe z1p (hbd z.1 z.2).1).ne') 0 1).inv₀
      fun x=>(ak x).ne'
    have a2:∀ x,qp h a b^2*(iw x)⁻¹≤(b:ℝ)^2*∫ y in 0..1,W_ (x,y) :=
     fun x=>by
      let c:ℝ→E2:=fun t=>e2 x ((b:ℝ)*t);have N:ContDiff ℝ ∞ c:=qC cd0 (cd0.mul cdi)
      have aF:qp h a b≤|(b:ℝ)| * ∫ t in 0..1,Y (e2 x t):=(ha0▸xU (a:=0) (b:=b) h N
       (qf (by simp[c,qa]) (by simp[c,qa]))).trans_eq
       (by
        rw[qT h N];have aD:∀ t,√(h.inner (qd (c t)) (deriv c t) (deriv c t))=|(b:ℝ)| * Y (c t) :=
         fun t=>by
          have hd:deriv c t=e2 0 (b:ℝ):=(vk (dC0 t x)
           (by simpa using(dId t).const_mul (b:ℝ))).deriv
          obtain⟨hE,hF,hG⟩:=zT hA (show 5≤M by omega) (c t)
          rw[show h.inner (qd (c t)) (deriv c t) (deriv c t)=h.inner (qd (c t)) _ _ from xf h (c t)
           hd hd];dsimp only[h];rw[ qR _ O g r,qD,
           hE,hF,hG];rw[sqrt_mul (sqN _),sqrt_sq (g _).le,mul_comm];congr 1
          simp[←sq,sqrt_sq_eq_abs]
        simp_rw[aD];rw[iCl]
        by_cases hb0:b=0;· simp[hb0]
        exact cAg (|(b:ℝ)| * ·) (zG (O.continuous.comp (q3 cc0 ci0))
         (fun y=>by
          have he:e2 x (y+1)=e2 x y+qa 0 1:=qf (by simp[qa]) (by simp[qa])
          simpa[he] using r (e2 x y) 0 1) hb0))
      have ad:=zP (P.continuous.comp (prodMk_right x))
       ((O.continuous.comp ae).comp (prodMk_right x))
       fun y=>lLe z1p (hbd x y).1
      have a5:(∫ t in 0..1,Y (e2 x t))^2 ≤
       (∫ t in 0..1,q7 A M x t*Y (e2 x t)^2)*∫ t in 0..1,(q7 A M x t)⁻¹:=ad
      have ac:qp h a b^2≤((b:ℝ)^2*∫ t in 0..1,W_ (x,t))*iw x :=
       (pow_le_pow_left₀ (zf h a b) aF 2).trans (by
        rw[mul_pow,sq_abs];refine(mlL a5 (sqN (b:ℝ))).trans_eq ?_
        simp only[W_,iw,mul_comm (Y _^2),mul_assoc])
      exact(mul_inv_le_iff₀ (ak x)).mpr ac
    have al:=iMo z01 ((a0.intervalIntegrable (μ:=volume) 0 1).const_mul _) (((cPI
      (f:=fun x y=>W_ (x,y)) ai 0 1).intervalIntegrable 0 1).const_mul _)
     fun x _=>a2 x
    rw[iCl,iCl,←qt ai] at al;have aB:=jF hA m;have aJ:0<∫ x in 0..1,(iw x)⁻¹:=lLe (by positivity) aB
    exact((le_div_iff₀ aJ).mpr al).trans (by
     rw[div_eq_mul_inv,mul_right_comm]
     exact mlR (mlL (inv_anti₀ (by positivity) aB) (sqN _)) (aw▸(zd h).le))
  · simp only[Qhi,if_neg ha0];obtain⟨U,hU,av,X⟩:=kM hA m;have aH:(a:ℝ)≠0:=Int.cast_ne_zero.mpr ha0
    let B:ℝ→E2→E2:=fun t z=>e2 (z 0+(a:ℝ)*t) (z 1+(b:ℝ)/(a:ℝ)*(U (z 0+(a:ℝ)*t)-U (z 0)))
    let E:E2→ℝ:=fun z=>Y z*√((a:ℝ)^2*q7 A M (z 0) (z 1)^2 +(b:ℝ)^2*(qZ A M (z 0)/A)^2)
    have a4:∀ z,qp h a b≤∫ t in 0..1,E (B t z):=fun z=>by
     let c:ℝ→E2:=fun t=>B t z;have N:ContDiff ℝ ∞ c:=qC (by fun_prop)
      (cd0.add (cd0.mul ((hU.comp (by fun_prop)).sub cd0)))
     refine(xU h N (qf (by simp[c,B,qa]) (by
       dsimp[c,B,qa];simp only[mul_zero,add_zero,sub_self,mul_one,
       X (z 0) a,add_sub_cancel_left];field_simp[aH]))).trans_eq ?_
     rw[qT h N];refine iCg fun t _=>?_;let dv:=e2 (a:ℝ) ((b:ℝ)*(qZ A M (z 0+(a:ℝ)*t)/A))
     have hd:deriv c t=dv:=(vk (by simpa using((dId t).const_mul (a:ℝ)).const_add (z 0))
      ((((((av (z 0+(a:ℝ)*t)).comp t (((dId t).const_mul (a:ℝ)).const_add
       (z 0))).sub_const (U (z 0))).const_mul ((b:ℝ)/(a:ℝ))).const_add (z 1)).congr_deriv (by
       have aI:(a:ℝ)≠0:=Int.cast_ne_zero.mpr ha0;field_simp[aI];ring))).deriv
     obtain⟨hE,hF,hG⟩:=zT hA (show 5≤M by omega) (c t)
     rw[show h.inner (qd (c t)) (deriv c t) (deriv c t)=h.inner (qd (c t)) _ _ from xf h (c t) hd
      hd];dsimp only[h];rw[ qR _ O g r,qD,hE,hF,hG,
      sqrt_mul (sqN _),sqrt_sq (g _).le]
     dsimp only[E,c,B,dv,cons_val_zero,cons_val_one];congr 2;ring
    have S:Continuous E:=O.continuous.mul (Continuous.sqrt
     ((cc0.mul ((P.continuous.comp ((qN 0).prodMk (qN 1))).pow 2)).add
      (cc0.mul (((Q.continuous.comp (qN 0)).div_const A).pow 2))))
    have an:∀ z k l,E (z+qa k l)=E z:=fun z k l=>by
     dsimp[E];rw[r];congr 2;simp only[qa,cons_val_zero,cons_val_one,hp]
     rw[show qZ A M (z 0+k)=qZ A M (z 0) by simpa using au.int_mul k (z 0)]
    have aE:∀ t,(∫ y in 0..1,∫ x in 0..1,E (B t (e2 x y))) =
     ∫ y in 0..1,∫ x in 0..1,E (e2 x y):=fun t=>by
     rw[qt (G:=fun z=>E (B t (e2 z.1 z.2)))
      (S.comp (q3 (by fun_prop) (cf2.add (cc0.mul
       ((hU.continuous.comp (by fun_prop)).sub (hU.continuous.comp cf1))))))]
     have a6:∀ x,(∫ y in 0..1,E (B t (e2 x y))) =∫ y in 0..1,E (e2 (x+(a:ℝ)*t) y):=fun x=>by
      set sh:=(b:ℝ)/(a:ℝ)*(U (x+(a:ℝ)*t)-U x)
      exact(integral_comp_add_right (fun y=>E (e2 (x+(a:ℝ)*t) y)) sh).trans (by
       rw[zero_add,add_comm 1];exact qL (f:=fun y=>E (e2 (x+(a:ℝ)*t) y)) (S.comp (q3 cc0 ci0))
        (fun y=>by
         have he:e2 (x+(a:ℝ)*t) (y+1)=e2 (x+(a:ℝ)*t) y+qa 0 1:=qf (by simp[qa]) (by simp[qa])
         simpa[he] using an _ 0 1) sh)
     let Ix:ℝ→ℝ:=fun x=>∫ y in 0..1,E (e2 x y)
     have a9:Continuous Ix:=cPI (f:=fun x y=>E (e2 x y)) (S.comp ae) 0 1
     simp_rw[a6];change (∫ x in 0..1,Ix (x+(a:ℝ)*t))=_
     rw[integral_comp_add_right Ix _,zero_add,add_comm 1,qL a9 (fun x=>iCg fun y _=>by
       simpa[show e2 (x+1) y=e2 x y+qa 1 0 from
        qf (by simp[qa]) (by simp[qa])] using an (e2 x y) 1 0)]
     exact(qt (S.comp ae)).symm
    have h3:Continuous (fun q:(ℝ×ℝ)×ℝ=>E (B q.2 (e2 q.1.1 q.1.2))) :=
     S.comp (q3 (by fun_prop) ((cf2.comp cf1).add (cc0.mul
      ((hU.continuous.comp (by fun_prop)).sub (hU.continuous.comp (cf1.comp cf1))))))
    have a7:qp h a b≤∫ y in 0..1,∫ x in 0..1,E (e2 x y):=by
     have h1:=xG cc0 (cPI (f:=fun z t=>E (B t (e2 z.1 z.2))) h3 0 1) fun x y=>a4 (e2 x y)
     simp only[integral_const,sub_zero,smul_eq_mul,one_mul] at h1
     have hf1:∀ y,(∫ x in 0..1,∫ t in 0..1,E (B t (e2 x y))) =
      ∫ t in 0..1,∫ x in 0..1,E (B t (e2 x y)):=fun y =>
      qt (G:=fun p:ℝ×ℝ=>E (B p.1 (e2 p.2 y))) (h3.comp ((cf2.prodMk cc0).prodMk cf1))
     simp_rw[hf1] at h1
     have h3c:Continuous (fun q:(ℝ×ℝ)×ℝ=>E (B q.1.1 (e2 q.2 q.1.2))) :=
      h3.comp ((cf2.prodMk (cf2.comp cf1)).prodMk (cf1.comp cf1))
     have hq:=qt (G:=fun p:ℝ×ℝ=>∫ x in 0..1,E (B p.1 (e2 x p.2)))
      (cPI (f:=fun(p:ℝ×ℝ) x=>E (B p.1 (e2 x p.2))) h3c 0 1)
     dsimp only at hq;rw[hq] at h1
     simpa[aE] using h1
    have ad:=z3 (f:=fun z=>E (e2 z.1 z.2)/W_ z) (w:=W_)
     ((S.comp ae).div ai fun z=>(ax z).ne') ai fun z=>(ax z).le
    have aG:∀ x y,(E (e2 x y)/W_ (x,y))^2*W_ (x,y) =
     (a:ℝ)^2*q7 A M x y+(b:ℝ)^2/A^2*(qZ A M x^2/q7 A M x y) :=
     fun x y=>by
      have af:0<q7 A M x y:=lLe z1p (hbd x y).1
      dsimp[E,W_];rw[div_pow,mul_pow,sq_sqrt (by positivity)]
      field_simp[af.ne',(g (e2 x y)).ne',ag.ne']
    simp_rw[fun x y=>div_mul_cancel₀ (E (e2 x y)) (ax (x,y)).ne',aG] at ad
    rw[k6 (F:=fun z=>q7 A M z.1 z.2) (G:=fun z=>qZ A M z.1^2/q7 A M z.1 z.2) P.continuous
     (((Q.continuous.comp cf1).pow 2).div P.continuous fun z=>(lLe z1p (hbd z.1 z.2).1).ne')
     ((a:ℝ)^2) ((b:ℝ)^2/A^2)] at ad
    exact(pow_le_pow_left₀ (zf h a b) a7 2).trans ((ad.trans (mlR (add_le_add (mlL ay (sqN _))
      (mlL ac (by positivity))) (aw▸(zd h).le))).trans_eq (by ring))
 let Dlo:ℕ→ℝ:=fun m=>(a:ℝ)^2 *(A+2*(1+(A-1)*((m+5:ℕ):ℝ))^2/((m+5:ℕ):ℝ)^3) +
  ((b:ℝ)^2/A^2+((m+5:ℕ):ℝ)⁻¹)*A
 have aq:∀ m,Q0^2/Dlo m≤zh (V m) a b:=fun m=>by
  set M:=m+5;obtain⟨Q,P,au,hp,hbd,_,_⟩:=z9 hA (show 5≤M by omega)
  obtain⟨_,hI,_,ac⟩:=xB hA (show 5≤M by omega);obtain⟨U,_,av,X⟩:=kM hA m
  let rq:E2→ℝ:=fun z=>(a:ℝ)^2*(qZ A M (z 0)/q7 A M (z 0) (z 1))^2 +((b:ℝ)/A)^2+(M:ℝ)⁻¹
  let Y:E2→ℝ:=fun z=>√(rq z)
  have O:ContDiff ℝ ∞ Y:=kU (((cd0.mul (((Q.comp
   (qc 0)).div (P.comp ((qc 0).prodMk (qc 1)))
   fun z=>(lLe z1p (hbd _ _).1).ne').pow 2)).add cd0).add
   cd0) fun _=>by dsimp[rq];positivity
  have g:∀ z,0<Y z:=fun _=>sqrt_pos.mpr (by dsimp[rq];positivity)
  have r:∀ z k l,Y (z+qa k l)=Y z:=fun z k l=>by
   dsimp[Y,rq];simp only[qa,cons_val_zero,cons_val_one,hp,
    show qZ A M (z 0+k)=qZ A M (z 0) by simpa using au.int_mul k (z 0)]
  set h:=qV (V m) Y O g r;have az:Q0≤qp h a b:=kX h a b fun c N a3=>by
   rw[qT h N];let fn:ℝ→ℝ:=fun t=>(a:ℝ)*qZ A M ((c t) 0)*(deriv c t) 0+(b:ℝ)/A*(deriv c t) 1
   have hd:∀ t,HasDerivAt (fun s=>A*(a:ℝ)*U ((c s) 0)+(b:ℝ)/A*(c s) 1) (fn t) t :=
    fun t=>by
     have am:=(N.differentiable qe t).hasDerivAt
     exact((((av _).comp t ((proj (0:Fin 2):E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t am)).const_mul (A*(a:ℝ))).add (((proj (1:Fin 2) :
       E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t am).const_mul ((b:ℝ)/A))).congr_deriv (by
      change A*(a:ℝ)*(qZ A M ((c t) 0)/A*(deriv c t) 0)+(b:ℝ)/A*(deriv c t) 1=_
      dsimp only[fn];field_simp[ag.ne'])
   have aC:=(N.of_le (by simp):ContDiff ℝ 1 c).continuous_deriv le_rfl
   have aA:Continuous fn:=((cc0.mul (Q.continuous.comp ((qN 0).comp
    N.continuous))).mul ((qN 0).comp aC)).add (cc0.mul ((qN 1).comp aC))
   have a1:(∫ t in 0..1,fn t)=Q0:=by
    rw[iFt (fun t _=>hd t) (aA.intervalIntegrable 0 1)]
    simp only[a3,PiLp.add_apply,qa,cons_val_zero,cons_val_one,X];dsimp[Q0];ring
   rw[←a1];refine iMo z01 (aA.intervalIntegrable 0 1)
    ((xr h N).intervalIntegrable 0 1) fun t _=>?_
   obtain⟨hE,hF,hG⟩:=zT hA (show 5≤M by omega) (c t)
   set F:=q7 A M ((c t) 0) ((c t) 1);have af:0<F:=lLe z1p (hbd _ _).1
   set u0:=F*(deriv c t) 0;set u1:=(deriv c t) 1;set c0:=(a:ℝ)*(qZ A M ((c t) 0)/F);set c1:=(b:ℝ)/A
   refine le_sqrt_of_sq_le ?_
   have hR:h.inner (qd (c t)) (deriv c t) (deriv c t)=(c0^2+c1^2+(M:ℝ)⁻¹)*(u0^2+u1^2) :=
    ((qR (V m) O g r _ _ _).trans (cAg (Y (c t)^2 * ·) (qD (V m) (c t) _ _))).trans (by
     rw[hE,hF,hG];dsimp only[Y,rq];rw[sq_sqrt (by positivity)]
     rw[show (a:ℝ)^2*(qZ A M ((c t) 0)/F)^2=c0^2 from(mul_pow _ _ _).symm]
     let d:E2:=deriv c t;change (c0^2+c1^2+(M:ℝ)⁻¹)*
      (F^2*(d 0*d 0)+0*(d 0*d 1+d 1*d 0)+1*(d 1*d 1))=(c0^2+c1^2+(M:ℝ)⁻¹)*((F*d 0)^2+d 1^2);ring)
   rw[hR,show fn t=c0*u0+c1*u1 by dsimp only[fn,c0,c1,u0,u1];field_simp[af.ne']]
   nlinarith[sqN (c0*u1-c1*u0),show 0≤(M:ℝ)⁻¹*(u0^2+u1^2) by positivity]
  have a8:qj h≤Dlo m:=by
   have heq:qj h=∫ y in 0..1,∫ x in 0..1,((a:ℝ)^2*(qZ A M x^2/q7 A M x y) +
     ((b:ℝ)^2/A^2+(M:ℝ)⁻¹)*q7 A M x y) :=
    iCg fun y _=>iCg fun x _=>by
     have af:0<q7 A M x y:=lLe z1p (hbd x y).1;rw[xh,aj]
     dsimp only[Y,rq,cons_val_zero,cons_val_one];change √_^2*q7 A M x y=_
     rw[sq_sqrt (by positivity)];field_simp[af.ne'];ring
   rw[heq,k6 (F:=fun z=>qZ A M z.1^2/q7 A M z.1 z.2) (G:=fun z=>q7 A M z.1 z.2)
    (((Q.continuous.comp cf1).pow 2).div P.continuous fun z=>(lLe z1p (hbd z.1 z.2).1).ne')
    P.continuous ((a:ℝ)^2) ((b:ℝ)^2/A^2+(M:ℝ)⁻¹)]
   have ay:(∫ y in 0..1,∫ x in 0..1,q7 A M x y)≤A:=by
    rw[hI];linarith[show 0≤(A-1)*zK/(M:ℝ)^4 from
     dvN (mlN (by linarith) (by linarith[xj.1])) (by positivity)]
   exact add_le_add (mlL ac (sqN _)) (mlL ay (by positivity))
  exact(div_le_div_of_nonneg_left (sqN _) (zd h) a8).trans
   ((dlR (pow_le_pow_left₀ (by dsimp[Q0];positivity) az 2)
    (zd h).le).trans (le_csSup (kC _ a b) ⟨Y,O,g,r,rfl⟩))
 have ap:Tendsto Qhi atTop (𝓝 Q0):=by
  by_cases ha0:a=0
  · simp_rw[Qhi,if_pos ha0];simpa[Q0,ha0,div_eq_mul_inv] using
     (tcN (x:=(b:ℝ)^2)).mul (ab.inv₀ ag.ne')
  · simp_rw[Qhi,if_neg ha0]
    convert (tcN (x:=A*(a:ℝ)^2)).add
     ((tcN (x:=(b:ℝ)^2/A^2)).mul (tcN.add aa)) using 2
    dsimp only[Q0];field_simp[ag.ne'];ring
 have ao:Tendsto (fun m=>Q0^2/Dlo m) atTop (𝓝 Q0):=by
  by_cases hQ0:Q0=0;· simp[hQ0]
  have hD:Tendsto Dlo atTop (𝓝 Q0):=by
   convert (tcN.mul (tcN.add aa)).add
    ((tcN.add ah).mul tcN) using 2
   dsimp only[Q0];field_simp[ag.ne'];ring
  have hq:Q0^2/Q0=Q0:=by rw[sq,mul_div_cancel_left₀ Q0 hQ0]
  have ht:=(tcN (x:=Q0^2)).div hD hQ0;rwa[hq] at ht
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le ao ap aq ar
private lemma xp {A : ℝ} (k : 1 ≤ A) :
 let c:ℕ→qB qr:=fun m=>zt A k (m+5) (by omega)
 (∀ m,1≤qj (c m)∧qj (c m)≤A) ∧
 Tendsto (fun m=>qj (c m)) atTop (𝓝 A) ∧
 (∀ a b:ℤ,Tendsto (fun m=>zh (c m) a b) atTop (𝓝 (A*(a:ℝ)^2+(b:ℝ)^2/A))) ∧
 (∀(m:ℕ) (a b:ℤ),b≠0 →A/(1+2*(1+(A-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3) ≤
   zI (c m) a b):=by
 intro c;have f:∀ m,qj (c m)=A-(A-1)*zK/((m+5:ℕ):ℝ)^4:=fun m=>by
  unfold qj;have p:∀ x y:ℝ,zx (c m) (e2 x y)=q7 A (m+5) x y:=fun x y=>by
   obtain⟨hE,r,q⟩:=zT k (show 5≤m+5 by omega) (e2 x y)
   have h1:=((z9 k (show 5≤m+5 by omega)).2.2.2.2.1 x y).1
   unfold zx;rw[hE,r,q];simp[sqrt_sq (by linarith:0≤q7 _ _ _ _)]
  simp_rw[p];exact(xB k (show 5≤m+5 by omega)).2.1
 have h:∀ m,1≤qj (c m)∧qj (c m)≤A:=fun m=>by
  refine⟨?_,by
   have n:0≤(A-1)*zK/((m+5:ℕ):ℝ)^4 :=dvN (mlN (by linarith) (by linarith[xj.1])) (by positivity)
   rw[f m];linarith⟩
  obtain⟨_,l,_,_,hbd,_,_⟩:=z9 k (show 5≤m+5 by omega)
  have h1:=xG cc0 l.continuous fun x y=>(hbd x y).1
  simp only[integral_const,sub_zero,smul_eq_mul,one_mul] at h1
  exact h1.trans_eq ((xB k (show 5≤m+5 by omega)).2.1.trans (f m).symm)
 have g:Tendsto (fun m=>qj (c m)) atTop (𝓝 A):=by
  simp_rw[f];simpa using tcN.sub (tcN.div_atTop
   ((tendsto_pow_atTop (α:=ℝ) (by norm_num:(4:ℕ)≠0)).comp
    (tendsto_natCast_atTop_atTop.comp (tAN 5))))
 exact⟨h,g,j7 k,k2 k⟩
private lemma wP {f : ℝ} (l : 1 < f) :
 let c:ℕ→qB qr:=fun m=>zt f l.le (m+5) (by omega)
 (∀ m p q,ql qn p q≤ql (c m) p q ∧ql (c m) p q≤ql qn p q+3/((m+5:ℕ):ℝ)) ∧
 TendstoUniformly (fun m (F:qr×qr)=>ql (c m) F.1 F.2) (fun F:qr×qr=>ql qn F.1 F.2) atTop ∧
 (∀ m,1≤qj (c m)∧qj (c m)≤f) ∧
 Tendsto (fun m=>qj (c m)) atTop (𝓝 f) ∧
 (∀ a b:ℤ,Tendsto (fun m=>zh (c m) a b) atTop (𝓝 (f*(a:ℝ)^2+(b:ℝ)^2/f))) ∧
 (∀ P>0,∀ᶠ m in atTop,(1/2)*log f-P≤zr qu (c m) qn ∧(1/2)*log f-P≤ze qu (c m) qn) ∧
 ¬ Tendsto (fun m=>zr qu (c m) qn) atTop (𝓝 0) ∧
 ¬ Tendsto (fun m=>ze qu (c m) qn) atTop (𝓝 0):=by
 intro c;have hbd:∀ m p q,ql qn p q≤ql (c m) p q ∧ql (c m) p q≤ql qn p q+3/((m+5:ℕ):ℝ) :=
  fun m=>vq l.le (by omega)
 obtain⟨n,h,hext,g⟩:=xp l.le;have Q:∀ i:Fin 2,qW qn (· i)=1:=fun i=>by
  have hd:∀ x,q2 qn (· i) x=1:=fun x=>by
   rw[vI,z8 I xa,
    show fderiv ℝ (fun z:E2=>z i) x=proj i from((proj i:E2 →L[ℝ] ℝ).hasFDerivAt (x:=x)).fderiv]
   fin_cases i<;>simp[qv]
  unfold qW;simp[hd]
 let cm:ℕ→ℝ:=fun m =>max 1 (f/(1+2*(1+(f-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3))
 have E:∀ m,(1/2)*log (cm m)≤zr qu (c m) qn:=fun m =>
  xW qu (le_max_left _ _) fun φ K_ ab V=>max_le V.1 (by
   obtain⟨Φ,Ψ,p,q,r,s,U,aa,O,M,G,N,B,y,_,_,_,ac,_⟩ :=xy φ
   have k:∀(i:Fin 2) (a b:ℤ),b≠0→(∀ x,(Φ (x+e2 1 0)) i=(Φ x) i+a) →
    (∀ x,(Φ (x+e2 0 1)) i=(Φ x) i+b) →
    f/(1+2*(1+(f-1)*((m+5:ℕ):ℝ))/((m+5:ℕ):ℝ)^3)≤K_:=fun i a b hb h1 h2=>by
    have he:=xS (kv V) aa U M O N G (qc i)
     fun u v=>⟨if i=0 then u else v,fun x=>by fin_cases i<;>simp[qa]⟩
    rw[Q i,mul_one] at he;exact((g m a b hb).trans (xR (c m) ((qc i).comp U) h1 h2)).trans he
   by_cases hs:s≠0
   · exact k 1 q s hs (fun x=>by simpa[qa] using cAg (· 1) (B x))
      (fun x=>by simpa[qa] using cAg (· 1) (y x))
   · exact k 0 p r (fun hr=>by have:=ac ab;simp[not_not.mp hs,hr] at this)
      (fun x=>by simpa[qa] using cAg (· 0) (B x))
      (fun x=>by simpa[qa] using cAg (· 0) (y x)))
 obtain⟨_,_,S⟩:=jG f;have ad:Tendsto (fun m=>(1/2)*log (cm m)) atTop (𝓝 ((1/2)*log f)) :=
  tcN.mul ((Real.continuousAt_log (by linarith)).tendsto.comp
   (by simpa[cm,max_eq_right l.le] using(tcN (x:=(1:ℝ))).max S))
 have Y:∀ P>0,∀ᶠ m in atTop,(1/2)*log f-P≤zr qu (c m) qn ∧(1/2)*log f-P≤ze qu (c m) qn:=fun P hε =>
  (ad.eventually (lt_mem_nhds (by linarith:(1/2)*log f-P<(1/2)*log f))).mono
   fun m hm=>⟨hm.le.trans (E m),(hm.le.trans (E m)).trans (zy _ _ _)⟩
 have hp:0<(1/2)*log f:=mul_pos (by norm_num) (log_pos l)
 have X:¬ Tendsto (fun m=>zr qu (c m) qn) atTop (𝓝 0):=fun ht=>by
  obtain⟨m,h1,h2⟩:=((Y ((1/4)*log f) (by linarith)).and
   (ht.eventually (gt_mem_nhds (show(0:ℝ)<(1/8)*log f by linarith)))).exists
  linarith[h1.1]
 exact⟨hbd,zV 5 (fun m F=>hbd m F.1 F.2),n,h,hext,
  Y,X,fun ht=>X (squeeze_zero (fun _=>zW _ _ _) (fun _=>zy _ _ _) ht)⟩
private lemma kd {τ₀ τ : K} (f : 0 < τ₀.im) (hτ : 0 < τ.im) {p : ℝ} {g : ℕ → qB qr}
 (hd : TendstoUniformly (fun m (N : qr × qr) => ql (g m) N.1 N.2)
  (fun N : qr × qr => ql (qb τ₀ f) N.1 N.2) atTop)
 (harea : ∀ M > 0, ∀ᶠ m in atTop, qj (g m) ≤ (p + M) * qj (qb τ₀ f))
 (hext : ∀ a b : ℤ, Tendsto (fun m => zh (g m) a b) atTop (𝓝 (zh (qb τ hτ) a b))) :
 1≤p∧xJ τ τ₀≤log p:=by
 have B:∀ l k:ℤ,qv τ₀ l k≤p*qv τ l k:=fun l k=>by
  refine lAd fun Q hε=>?_
  have x:∀ c:ℝ,0<c→c<1 →((1-c)/(1+4*c))^2*qv τ₀ l k≤(p+c)*qv τ l k :=
   fun c n r=>by
    have h1:∀ᶠ m in atTop,((1-c)/(1+4*c))^2*(τ₀.im*qv τ₀ l k) ≤((p+c) * τ₀.im)*zh (g m) k (-l):=by
     filter_upwards[x5 f hd n r,harea c n] with m S G
     have hbd:=kC (g m) k (-l);rw[vG] at G
     have E:=pow_le_pow_left₀ (mlN (by positivity) (zf _ _ _)) (S k (-l)) 2
     rw[mul_pow,xQ,cast_neg,neg_neg,sq_sqrt (mlN f.le (xL f l k))] at E
     have h2:=(div_le_iff₀ (zd (g m))).mp (zz (g m) k (-l) hbd)
     have q:0≤zh (g m) k (-l) :=(dvN (sqN _) (zd _).le).trans (zz (g m) k (-l) hbd)
     exact E.trans ((mul_comm (zh _ _ _) _▸h2).trans (mlR G q))
    have y:((1-c)/(1+4*c))^2*(τ₀.im*qv τ₀ l k) ≤((p+c) * τ₀.im)*qv τ l k:=by
     have P:=hext k (-l);rw[jx,cast_neg,neg_neg] at P
     exact le_of_tendsto_of_tendsto tcN (tcN.mul P) h1
    have:=(div_le_div_iff_of_pos_right f).mpr y
    have X:((1-c)/(1+4*c))^2*(τ₀.im*qv τ₀ l k) / τ₀.im =
     ((1-c)/(1+4*c))^2*qv τ₀ l k:=by field_simp[f.ne']
    have V:(p+c) * τ₀.im*qv τ l k / τ₀.im=(p+c)*qv τ l k:=by field_simp[f.ne']
    rwa[X,V] at this
  have z:Tendsto (fun c:ℝ =>
   (p+c)*qv τ l k-((1-c)/(1+4*c))^2*qv τ₀ l k)
   (𝓝 0) (𝓝 (p*qv τ l k-qv τ₀ l k)):=by
   have U:ContinuousAt (fun c:ℝ =>
    (p+c)*qv τ l k-((1-c)/(1+4*c))^2*qv τ₀ l k) 0 :=
    ((ca0.add continuousAt_id).mul ca0).sub
     ((((ca0.sub continuousAt_id).div
      (ca0.add (ca0.mul continuousAt_id))
      (by norm_num)).pow 2).mul ca0)
   simpa using U.tendsto
  obtain⟨M,hδ,O⟩:=Metric.tendsto_nhds_nhds.mp z Q hε;let c:=min (1/2) (M/2)
  have n:0<c:=lt_min (by norm_num) (half_pos hδ)
  have r:c<1:=(min_le_left _ _).trans_lt (by norm_num)
  have F:=O (show dist c 0<M by
   rw[rDE,sub_zero,abs_of_pos n];linarith[show c≤M/2 from min_le_right _ _])
  rw[rDE] at F;linarith[x c n r,(abs_lt.mp F).2]
 have s:exp (xJ τ τ₀)≤p:=(kg hτ f p).mp B;have h1:1≤p:=(one_le_exp (x4 hτ f)).trans s
 exact⟨h1,(Real.le_log_iff_exp_le (by linarith)).mpr s⟩
private lemma wT {s : ℝ} (y : 1 ≤ s) (B : ℝ) :
 let hτs:0<(I/(s:K)).im:=jf y
 (∃ f:ℕ→qB qr,TendstoUniformly (fun m (k:qr×qr)=>ql (f m) k.1 k.2)
   (fun k:qr×qr=>ql qn k.1 k.2) atTop ∧
  (∀ z>0,∀ᶠ m in atTop,qj (f m)≤B+z) ∧
  (∀ a b:ℤ,Tendsto (fun m=>zh (f m) a b) atTop (𝓝 (zh (qb (I/(s:K)) hτs) a b)))) ↔
 1≤B∧xJ (I/(s:K)) I≤log B:=by
 intro hτs;have x:0<s:=by linarith
 have r:qn=qb I xa:=vI;refine⟨fun⟨f,hd,M,hext⟩=>?_,fun⟨S,g⟩=>?_⟩
 · exact kd xa hτs (r▸hd) (fun z hδ=>by rw[vG];simpa using M z hδ) hext
 · have P:s≤B:=by rw[v8 y] at g;exact(Real.log_le_log_iff x (by linarith)).mp g
   let f:ℕ→qB qr:=fun m=>zt s y (m+5) (by omega);obtain⟨l,_,hext,_⟩:=xp y
   have n:TendstoUniformly (fun m (k:qr×qr)=>ql (f m) k.1 k.2)
    (fun k:qr×qr=>ql qn k.1 k.2) atTop:=by
    rw[tendstoUniformly_iff];intro Q hε;obtain⟨N,X⟩:=exists_nat_gt (3/Q)
    refine eventually_atTop.mpr ⟨N,fun m hm ⟨p,q⟩=>?_⟩
    obtain⟨h1,h2⟩:=vq y (show 5≤m+5 by omega) p q;have F:(0:ℝ)<((m+5:ℕ):ℝ):=cast_pos.mpr (by omega)
    rw[rDE,aSC,abs_of_nonneg (sub_nonneg.mpr h1)];have U:3/((m+5:ℕ):ℝ)<Q:=by
     rw[div_lt_iff₀ F];have V:=(div_lt_iff₀ hε).mp X
     have:(N:ℝ)<((m+5:ℕ):ℝ):=by exact_mod_cast (show N<m+5 by omega)
     nlinarith
    linarith
   have O:∀ c d:ℤ,qv (I/(s:K)) c d=(c:ℝ)^2/s+s*(d:ℝ)^2 :=
    fun c d=>by
     unfold qv;have E:(I/(s:K)).re=0:=wI s;have G:(I/(s:K)).im=s⁻¹:=wi s
     rw[E,G];field_simp[x.ne'];ring
   refine⟨f,n,fun z hδ=>eFA fun m=>by linarith[(l m).2],
    fun a b=>by
     rw[jx,show(-(b:ℝ))=((-b:ℤ):ℝ) by push_cast;ring,O]
     convert hext a b using 2;push_cast;ring⟩
private lemma j6 {S : Type} [TpS S] [T2Space S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S)
 {e : OPH S E2}
 (he : e ∈ maximalAtlas I2 ∞ S) {p : S} (hp : p ∈ e.source)
 {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
 (z : cBl (e p) r ⊆ e.target)
 (ab : ∀ x ∈ cBl (e p) r, ∀ v : E2,
  c * ‖v‖ ≤ √(g.inner (e.symm x) (mfderiv I2 I2 e.symm x v) (mfderiv I2 I2 e.symm x v)))
 {γ : ℝ → S} (m : ContMDiff I1 I2 ∞ γ) (h0 : γ 0 = p)
 (hq : γ 1 ∉ e.source ∩ e ⁻¹' ball (e p) r) :
 c*r≤xD g γ:=by
 let W_:Set S:=e.source ∩ e ⁻¹' ball (e p) r;have ah:IsOpen W_:=e.isOpen_inter_preimage iOB
 let N:Set ℝ:={t∈Icc (0:ℝ) 1 | γ t∉W_}
 have Y:IsCompact N:=iCp.inter_right (ah.isClosed_compl.preimage m.continuous)
 let τ : ℝ:=sInf N;have hτ : τ∈N:=Y.isClosed.csInf_mem ⟨1,⟨z01,le_rfl⟩,hq⟩ Y.bddBelow
 have ai:γ 0∈W_:=h0.symm▸⟨hp,mBS hr⟩;have hτp:0 < τ:=lLN hτ.1.1 fun h=>hτ.2 (h▸ai)
 have q:∀ t∈Ico (0:ℝ) τ,γ t∈W_:=fun t f =>
  of_not_not fun hn=>not_lt.mpr (csInf_le Y.bddBelow ⟨⟨f.1,f.2.le.trans hτ.1.2⟩,hn⟩) f.2
 have X:∀ t∈Icc (0:ℝ) τ,γ t∈e.source∧e (γ t)∈cBl (e p) r:=fun t f=>by
  rcases eq_or_lt_of_le f.2 with rfl | U
  · have O:IsClosed (e.symm '' cBl (e p) r) :=
     ((iCB (e p) r).image_of_continuousOn
      (e.continuousOn_symm.mono z)).isClosed
    let sq:ℕ→ℝ:=fun j=>τ*(1-1/((j+2:ℕ):ℝ));have hsq:Tendsto sq atTop (𝓝 τ):=by
     have h12:∀ j:ℕ,(j:ℝ)+1+1=((j+2:ℕ):ℝ):=fun j=>by push_cast;ring
     simpa[sq,h12] using(tcN (x:=τ)).mul ((tcN (x:=(1:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tAN 1)))
    obtain⟨y,hy,Q⟩:=O.mem_of_tendsto (m.continuous.continuousAt.tendsto.comp hsq)
     (of_forall fun j=>by
      have hj:1<((j+2:ℕ):ℝ):=by exact_mod_cast (show 1<j+2 by omega)
      have hj0:(0:ℝ)<1/((j+2:ℕ):ℝ):=div_pos z1p (by linarith)
      have hj1:1/((j+2:ℕ):ℝ)<1:=by rw[div_lt_one (by linarith)];exact hj
      obtain⟨h1,h2⟩:=q (sq j) ⟨mlN hτp.le (by linarith),by dsimp only[sq];nlinarith⟩
      exact⟨e (γ (sq j)),bCB h2,e.left_inv h1⟩)
    exact⟨Q▸e.map_target (z hy),by rw[←Q,e.right_inv (z hy)];exact hy⟩
  · exact⟨(q t ⟨f.1,U⟩).1,bCB (q t ⟨f.1,U⟩).2⟩
 let k:ℝ→E2:=e∘γ
 have n:∀ t∈Icc (0:ℝ) τ,ContDiffAt ℝ ∞ k t ∧c*‖deriv k t‖≤√(g.inner (γ t)
   (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ))):=fun t f=>by
  have hw:=X t f;have G:ContDiffAt ℝ ∞ k t:=((cMx he hw.1).comp t m.contMDiffAt).contDiffAt
  refine⟨G,(ab (k t) hw.2 (deriv k t)).trans_eq ?_⟩
  have ac:e.symm∘k =ᶠ[𝓝 t] γ:=evM
   (m.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hw.1))
   fun _ hs=>e.left_inv hs
  have af:=dFL (mfderiv_comp t ((cSM he (z hw.2)).mdifferentiableAt qe)
   (G.contMDiffAt.mdifferentiableAt qe)) (1:ℝ)
  have ad:mfderiv I1 I2 k t (1:ℝ)=deriv k t:=by
   rw[mfderiv_eq_fderiv];exact(dFL (G.differentiableAt qe).hasDerivAt.hasFDerivAt.fderiv 1).trans
    (one_smul ℝ _)
  have hm:(mfderiv I2 I2 e.symm (k t) (deriv k t):E2)=mfderiv I1 I2 γ t (1:ℝ) :=
   (cAg (fun v=>(mfderiv I2 I2 e.symm (k t) v:E2)) ad.symm).trans
    (af.symm.trans (dFL ac.mfderiv_eq (1:ℝ)))
  have hh:∀{a b:S},a=b→∀(u:TSp I2 a) (v:TSp I2 b),(u:E2)=(v:E2)→g.inner a u u=g.inner b v v:=by
   rintro a _ rfl u v hv;exact cA2 (fun x y=>g.inner a x y) hv hv
  exact cAg sqrt (hh (e.left_inv hw.1) _ _ hm)
 have ae:ContinuousOn (deriv k) (Icc 0 τ):=fun t f =>((cAp ℝ E2 (1:ℝ)).continuous.continuousAt.comp
   (((n t f).1.of_le (by simp)).continuousAt_fderiv one_ne_zero)).continuousWithinAt
 have V:IntervalIntegrable (deriv k) volume 0 τ :=
  (ae.mono (by rw[Set.uIcc_of_le hτp.le])).intervalIntegrable
 have l:=qz g m;have hτr:r≤‖k τ - k 0‖:=by
  have hn:k τ ∉ ball (e p) r:=fun h=>hτ.2 ⟨(X τ ⟨hτp.le,le_rfl⟩).1,h⟩
  rw[mem_ball,dEq,show e p=k 0 by simp[k,h0]] at hn;exact le_of_not_gt hn
 rw[←iFL hτp.le (fun t f=>(n t f).1.continuousAt.continuousWithinAt)
  (fun t f=>((n t ⟨f.1.le,f.2.le⟩).1.differentiableAt qe).hasDerivAt) V] at hτr
 have hi:c*r≤∫ t in (0:ℝ)..τ,√(g.inner (γ t)
  (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ))):=by
  refine(mlL (hτr.trans (norm_integral_le_integral_norm hτp.le)) hc.le).trans ?_
  rw[←iCl];exact iMo hτp.le (V.norm.const_mul c) (l.intervalIntegrable 0 τ) fun t f=>(n t f).2
 have P:=iAj (l.intervalIntegrable (μ:=volume) 0 τ) (l.intervalIntegrable τ 1)
 have B:=iNn (μ:=volume) hτ.1.2 fun t _=>srN (g.inner (γ t) (mfderiv I1 I2 γ t (1:ℝ))
   (mfderiv I1 I2 γ t (1:ℝ)))
 change c*r≤∫ t in 0..1,_;linarith only[hi,P,B]
private lemma qS0 {S : Type} [TpS S] [ChS E2 S] [IsManifold I2 ∞ S]
 (g : qB S) (q : S) (s : ℝ) (u : TSp I2 q) :
 g.inner q (s • u) (s • u) = s ^ 2 * g.inner q u u := by
 rw[(g.inner q).map_smul,lSA,(g.inner q u).map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
private lemma qA0 {S : Type} [TpS S] [ChS E2 S] [IsManifold I2 ∞ S]
 (g : qB S) (q : S) (u v : TSp I2 q) :
 g.inner q (u + v) (u + v) = g.inner q u u + 2 * g.inner q u v + g.inner q v v := by
 rw[(g.inner q).map_add,lAA,(g.inner q u).map_add,(g.inner q v).map_add,g.symm q v u];ring
private lemma yk0 {S : Type} [TpS S] [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) (p : S)
 {r : ℝ} (m : 0 < r) (B : cBl (chartAt E2 p p) r ⊆ (chartAt E2 p).target) :
 ∃ c > 0, ∀ x ∈ cBl (chartAt E2 p p) r, ∀ v : E2, c * ‖v‖ ≤ √(g.inner ((chartAt E2 p).symm x)
  (mfderiv I2 I2 (chartAt E2 p).symm x v) (mfderiv I2 I2 (chartAt E2 p).symm x v)) := by
 let e:=chartAt E2 p;let Q:E2×E2→ℝ:=fun a=>g.inner (e.symm a.1)
  (mfderiv I2 I2 e.symm a.1 a.2) (mfderiv I2 I2 e.symm a.1 a.2)
 obtain⟨Y,X⟩:=vn g p B;have he0:e2 1 0∈sphere (0:E2) 1:=mSN.mpr (by rw[zF];norm_num)
 obtain⟨xm,M,y⟩:=((iCB (e p) r).prod
  (isCompact_sphere (0:E2) 1)).exists_isMinOn ⟨(e p,e2 1 0),mCB m.le,he0⟩ Y
 refine⟨√(Q xm),sqrt_pos.mpr (X xm M),fun x hx v=>?_⟩
 by_cases hv:v=0;· rw[hv,norm_zero,mul_zero];exact srN _
 have hn:=norm_pos_iff.mpr hv;have hi:=inv_nonneg.mpr hn.le;let w:E2:=‖v‖⁻¹•v
 have hs:w∈sphere (0:E2) 1:=mSN.mpr (by rw[norm_smul,norm_of_nonneg hi,iMC hn.ne'])
 have hq:Q (x,w)=‖v‖⁻¹^2*Q (x,v):=by
  have hw:mfderiv I2 I2 e.symm x w=‖v‖⁻¹•mfderiv I2 I2 e.symm x v:=map_smul _ _ _
  dsimp only[Q];rw[hw];exact qS0 g (e.symm x) ‖v‖⁻¹ _
 have h2:=srL ((y (show(x,w)∈cBl (e p) r×ˢsphere (0:E2) 1 from⟨hx,hs⟩)).trans_eq hq)
 rw[sqrt_mul (sqN _),sqrt_sq hi] at h2;exact(le_inv_mul_iff₀' hn).mp h2
private lemma yk {S : Type} [TpS S] [T2Space S] [CnS S]
 [ChS E2 S] [IsManifold I2 ∞ S] (g : qB S) {p q : S} (P : p ≠ q) :
 0<ql g p q:=by
 let e:=chartAt E2 p;have F:=mCS E2 p;have he:=sMA (I:=I2) (n:=∞) (cMA E2 p)
 obtain⟨U,V,hpU,O⟩:=t1Space_iff_exists_open.mp inferInstance P
 obtain⟨b,h,l⟩:=oMp.mp e.open_target (e p) (e.map_source F)
 obtain⟨a,f,k⟩:=oMp.mp (e.isOpen_inter_preimage_symm V) (e p)
  ⟨e.map_source F,by change e.symm (e p)∈U;rwa[e.left_inv F]⟩
 have s:0<min b a:=lt_min h f;let r:=min b a/2;have m:0 < r:=half_pos s
 have B:cBl (e p) r⊆e.target :=(cBB (half_lt_self s)).trans ((bSB (min_le_left _ _)).trans l)
 obtain⟨c,z,N⟩:=yk0 g p m B
 refine lLe (mul_pos z m) (le_csInf (xM g p q) fun _ ⟨γ,G,h0,h1,hL⟩=>hL▸j6 g he F m z B N G h0
   fun⟨hs,hb⟩=>O (h1▸by
    have:=(k (bSB ((half_le_self s.le).trans (min_le_right _ _)) hb)).2
    change e.symm (e (γ 1))∈U at this;rwa[e.left_inv hs] at this))
private def zE : ℝ := 1 / 64
private def qk : ℝ := 1 / 32
private def xc : ℝ := 1 / 16
private def zU : E2 := e2 (1 / 2) (1 / 4)
private def zS : E2 := e2 (1 / 2) (3 / 4)
private lemma vm (s : ℝ) (k : ℤ) : |s - (round s : ℤ)| ≤ |s - (k : ℝ)| := by
 by_cases he:round s=k;· rw[he]
 have a:(1:ℝ)≤|((round s:ℤ):ℝ)-(k:ℝ)|:=by exact_mod_cast one_le_abs (sub_ne_zero.mpr he)
 have b:=abs_sub (s-(k:ℝ)) (s-(round s:ℤ))
 rw[show(s-(k:ℝ))-(s-(round s:ℤ))=((round s:ℤ):ℝ)-(k:ℝ) by ring] at b
 linarith only[abs_sub_round s,a,b]
private lemma vB : Continuous (fun t : ℝ => |t - (round t : ℤ)|) :=
 Metric.continuous_iff.mpr fun t b hε=>⟨b,hε,fun s a=>by
  rw[rDE] at a ⊢;have h1 : |s-(round s:ℤ)| ≤ |s-t| + |t-(round t:ℤ)| :=
   (vm s (round t)).trans (by
    rw[show s-(round t:ℝ)=(s-t)+(t-(round t:ℝ)) by ring];exact abs_add_le _ _)
  have h2 : |t-(round t:ℤ)| ≤ |s-t| + |s-(round s:ℤ)| :=
   (vm t (round s)).trans (by
    rw[show t-(round s:ℝ)=(t-s)+(s-(round s:ℝ)) by ring,aSC s t]
    exact abs_add_le _ _)
  exact abs_lt.mpr ⟨by linarith only[h2,a],by linarith only[h1,a]⟩⟩
private def qG (z : E2) : E2 := e2 (z 0 - (round (z 0) : ℤ)) (z 1 - (round (z 1) : ℤ))
private lemma v6 (z : E2) (a b : ℤ) : qG (z + qa a b) = qG z :=
 qf (by dsimp[qG,qa];rw[vd];push_cast;ring) (by dsimp[qG,qa];rw[vd];push_cast;ring)
private lemma jk (z : E2) : xC (z - qG z) :=
 ⟨round (z 0),round (z 1),qf (by simp[qG,qa]) (by simp[qG,qa])⟩
private lemma v5 {w : E2} (a : |w 0| < 1 / 2) (h1 : |w 1| < 1 / 2) : qG w = w :=
 qf (by rw[qG,wc,qs (k:=0) (by simpa using a)];simp)
  (by rw[qG,w9,qs (k:=0) (by simpa using h1)];simp)
private lemma qg (w : E2) (i : Fin 2) : |w i| ≤ ‖w‖ := by
 rw[←sqrt_sq (aNn (w i)),sq_abs,zF];exact srL (by fin_cases i<;>simp[sqN])
private def qA (c : E2) (p : qr) : ℝ :=
 Quotient.liftOn p (fun x=>‖qG (x-c)‖) fun x y ⟨a,b,f⟩=>by
  have he:x-c=(y-c)+qa a b:=by change x-y=qa a b at f;rw[←f];abel
  change ‖qG (x-c)‖ = ‖qG (y-c)‖;rw[he,v6]
private lemma xo (c : E2) : Continuous (qA c) := by
 refine cql _ ?_
 have heq:(fun x:E2=>‖qG (x-c)‖)=fun x =>√(|x 0-c 0-(round (x 0-c 0):ℤ)| ^ 2 +
   |x 1-c 1-(round (x 1-c 1):ℤ)| ^ 2) :=
  funext fun x=>by rw[zF];simp[qG,sq_abs]
 rw[heq]
 exact Real.continuous_sqrt.comp (((vB.comp ((qc (n:=∞) 0).continuous.sub cc0)).pow 2).add
   ((vB.comp ((qc (n:=∞) 1).continuous.sub cc0)).pow 2))
private lemma qE (c : E2) {w : E2} (a : ‖w‖ < 1 / 2) :
 qA c (qd (c+w))=‖w‖:=by
 change ‖qG ((c+w)-c)‖=‖w‖;rw[add_sub_cancel_left,v5 ((qg w 0).trans_lt a) ((qg w 1).trans_lt a)]
private lemma ke {c : E2} {p : qr} {r : ℝ} (g : qA c p < r) :
 ∃ w:E2,‖w‖ = qA c p∧‖w‖ < r∧p=qd (c+w):=by
 obtain⟨x,rfl⟩:=qRp p;refine⟨qG (x-c),rfl,g,qh.mpr ?_⟩
 obtain⟨a,b,f⟩:=jk (x-c);exact⟨a,b,by rw[←f];abel⟩
private lemma xs {c w₁ w₂ : E2} (h₁ : ‖w₁‖ < 1 / 2) (h₂ : ‖w₂‖ < 1 / 2)
 (heq : qd (c + w₁) = qd (c + w₂)) : w₁ = w₂ := by
 obtain⟨a,b,h⟩:=qh.mp heq;have q:w₁-w₂=qa a b:=by rw[←h];abel
 have f:∀ i:Fin 2,|(qa a b) i| < 1:=fun i=>by
  have r:=cAg (fun z:E2=>z i) q;have p:=abs_lt.mp ((qg w₁ i).trans_lt h₁)
  have n:=abs_lt.mp ((qg w₂ i).trans_lt h₂);rw[←r,pSA]
  exact abs_lt.mpr ⟨by linarith only[p.1,n.2],by linarith only[p.2,n.1]⟩
 have m : |(a:ℝ)| < 1:=by simpa[qa] using f 0
 have l : |(b:ℝ)| < 1:=by simpa[qa] using f 1
 have k:a=0:=abs_lt_one_iff.mp (by exact_mod_cast m)
 have g:b=0:=abs_lt_one_iff.mp (by exact_mod_cast l)
 exact sub_eq_zero.mp (q.trans (qf (by simp[qa,k]) (by simp[qa,g])))
private lemma zC (m : ℤ) : (1 / 2 : ℝ) ≤ |1 / 2 - (m : ℝ)| := by
 have a:(1:ℝ)≤|(1:ℝ)-2*(m:ℝ)|:=by exact_mod_cast one_le_abs (show(1-2*m:ℤ)≠0 by omega)
 rw[show(1/2:ℝ)-(m:ℝ)=(1/2)*(1-2*(m:ℝ)) by ring,
  abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/2)];linarith only[a]
private lemma q0 (p : qr) : 1 / 2 ≤ qA zU p + qA zS p := by
 obtain⟨x,rfl⟩:=qRp p;have g:=qg (qG (x-zU)) 1;have f:=qg (qG (x-zS)) 1
 dsimp only[qA,qG,cons_val_one,cons_val_zero,cons_val_one] at g f ⊢
 set b:ℤ:=round ((x-zU) 1);set a:ℤ:=round ((x-zS) 1)
 have c:(1/2:ℝ)≤|(x-zU) 1-(b:ℝ)| + |(x-zS) 1-(a:ℝ)| :=
  (zC (b-a)).trans (by
   rw[show(1/2:ℝ)-((b-a:ℤ):ℝ) =((x-zU) 1-(b:ℝ))-((x-zS) 1-(a:ℝ)) by
     simp only[pSA,zU,zS];push_cast;ring]
   exact abs_sub _ _)
 exact c.trans (add_le_add g f)
private def zl (w : E2) : E2 := (qk ^ 2 / ‖w‖ ^ 2) • e2 (w 0) (-w 1)
private lemma kw {w : E2} (c : w ≠ 0) : ‖zl w‖ = qk ^ 2 / ‖w‖ := by
 have a:0<‖w‖:=norm_pos_iff.mpr c;have b:‖e2 (w 0) (-w 1)‖=‖w‖:=by rw[zF,zF];simp
 unfold zl;rw[norm_smul,norm_eq_abs,abs_of_pos (div_pos (by unfold qk;norm_num)
  (sq_pos_of_pos a)),b];field_simp[a.ne']
private lemma x6 {w : E2} (c : w ≠ 0) : zl (zl w) = w := by
 have b:‖w‖≠0:=(norm_pos_iff.mpr c).ne';have a:(qk:ℝ)≠0:=by unfold qk;norm_num
 have f:‖zl w‖=qk^2/‖w‖:=kw c;change (qk^2/‖zl w‖ ^ 2)•e2 ((zl w) 0) (-(zl w) 1)=w
 rw[f];refine qf ?_ ?_ <;>
  (simp only[zl,pMA,smul_eq_mul,cons_val_zero,cons_val_one];field_simp[b,a])
private lemma qQ {w : E2} (h1 : zE < ‖w‖) (h2 : ‖w‖ < xc) :
 zE<‖zl w‖ ∧ ‖zl w‖ < xc:=by
 have a:0<‖w‖:=lt_trans (by unfold zE;norm_num) h1
 rw[kw (norm_ne_zero_iff.mp a.ne'),lt_div_iff₀ a,div_lt_iff₀ a]
 have c:(1/64:ℝ)<‖w‖:=h1;have b:‖w‖ < 1/16:=h2
 unfold zE qk xc;exact⟨by linarith only[b],by linarith only[c]⟩
private def ko (w : E2) : E2 →L[ℝ] E2 :=
 let s:=qk^2/(w 0^2+w 1^2)^2;let a:=w 1^2-w 0^2;let b := -(2*w 0*w 1)
 ((s*a)•(proj (0:Fin 2):E2 →L[ℝ] ℝ) +(s*b)•(proj (1:Fin 2):E2 →L[ℝ] ℝ)).smulRight (e2 1 0) +
 ((-(s*b))•(proj (0:Fin 2):E2 →L[ℝ] ℝ) +(s*a)•(proj (1:Fin 2):E2 →L[ℝ] ℝ)).smulRight (e2 0 1)
private lemma zY {w : E2} (l : w ≠ 0) :
 HasFDerivAt zl (ko w) w∧ContDiffAt ℝ ∞ zl w:=by
 have c:0<w 0^2+w 1^2:=by rw[←qJ];exact sq_pos_of_pos (norm_pos_iff.mpr l)
 let b:E2 →L[ℝ] ℝ:=proj 0;let a:E2 →L[ℝ] ℝ:=proj 1
 have m:HasFDerivAt (fun z:E2=>z 0^2+z 1^2) ((2*w 0)•b+(2*w 1)•a) w:=by
  have h:=((b.hasFDerivAt (x:=w)).pow 2).add ((a.hasFDerivAt (x:=w)).pow 2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u=>?_)
  simp[b,a]
 have k:HasFDerivAt (fun z:E2=>qk^2/(z 0^2+z 1^2))
  ((-(qk^2/(w 0^2+w 1^2)^2))•((2*w 0)•b+(2*w 1)•a)) w:=by
  have n:=((hasDerivAt_inv c.ne').comp_hasFDerivAt w m).const_mul (qk^2)
  refine(by
   simpa[div_eq_mul_inv] using n :
   HasFDerivAt (fun z:E2=>qk^2/(z 0^2+z 1^2)) _ w).congr_fderiv
   (ContinuousLinearMap.ext fun u=>?_)
  simp[b,a];ring
 have heq:zl=fun z:E2=>(qk^2/(z 0^2+z 1^2)*z 0)•e2 1 0 +(qk^2/(z 0^2+z 1^2)*(-z 1))•e2 0 1 :=
  funext fun z=>qf (by simp[zl,qJ]) (by simp[zl,qJ])
 refine⟨?_,?_⟩
 · rw[heq]
   refine(((k.mul (b.hasFDerivAt (x:=w))).smul_const (e2 1 0)).add
    ((k.mul (a.hasFDerivAt (x:=w)).neg).smul_const (e2 0 1))).congr_fderiv
    (ContinuousLinearMap.ext fun u=>qf ?_ ?_) <;>
    (have g:=c.ne';simp[ko,b,a];field_simp[g];ring)
 · rw[heq];have f:ContDiffAt ℝ ∞ (fun z:E2=>qk^2/(z 0^2+z 1^2)) w :=
    contDiffAt_const.div ((b.contDiff.contDiffAt.pow 2).add (a.contDiff.contDiffAt.pow 2)) c.ne'
   exact((f.mul b.contDiff.contDiffAt).smul contDiffAt_const).add
    ((f.mul a.contDiff.contDiffAt.neg).smul contDiffAt_const)
private lemma wa {w : E2} (f : w ≠ 0) (u v : E2) :
 let c:=(qk^2/‖w‖ ^ 2)^2;let L:=ko w
 (L u) 0*(L v) 0+(L u) 1*(L v) 1=c*(u 0*v 0+u 1*v 1) ∧
 (L u) 0*(L v) 1-(L u) 1*(L v) 0=c*(u 0*v 1-u 1*v 0):=by
 have a:w 0^2+w 1^2≠0:=by rw[←qJ];exact(sq_pos_of_pos (norm_pos_iff.mpr f)).ne'
 have b:∀ z:E2,(ko w z) 0 =(qk^2/(w 0^2+w 1^2)^2)*((w 1^2-w 0^2)*z 0-2*w 0*w 1*z 1) ∧(ko w z) 1 =
   (qk^2/(w 0^2+w 1^2)^2)*(2*w 0*w 1*z 0+(w 1^2-w 0^2)*z 1) :=
  fun z=>⟨by simp[ko];ring,by simp[ko];ring⟩
 dsimp only;rw[(b u).1,(b u).2,(b v).1,(b v).2,qJ]
 exact⟨by field_simp[a];ring,by field_simp[a];ring⟩
private def qP (g : ℕ) (k : Fin (max g 1)) (p : qr) : Prop :=
 (0<k.1 → zE<qA zU p)∧(k.1+1<max g 1 → zE<qA zS p)
private lemma km (g : ℕ) (k : Fin (max g 1)) : IsOpen {p : qr | qP g k p} := by
 have h1:IsOpen {p:qr | 0<k.1→zE<qA zU p}:=by
  by_cases hk:0<k.1
  · simpa[hk] using isOpen_lt cc0 (xo zU)
  · simp[hk]
 have h2:IsOpen {p:qr | k.1+1<max g 1→zE<qA zS p}:=by
  by_cases hk:k.1+1<max g 1
  · simpa[hk] using isOpen_lt cc0 (xo zS)
  · simp[hk]
 exact h1.inter h2
private abbrev vS (g : ℕ) : Type := {q : Fin (max g 1) × qr // qP g q.1 q.2}
private def wv (g : ℕ) (a b : vS g) : Prop := a.1.1.1+1=b.1.1.1∧∃ w:E2,zE<‖w‖ ∧ ‖w‖ < xc ∧
  a.1.2=qd (zS+w)∧b.1.2=qd (zU+zl w)
private lemma jV {g : ℕ} {a b c : vS g} (h1 : wv g a b) (h2 : wv g b c) :
 False:=by
 obtain⟨_,q,k,h,_,n⟩:=h1;obtain⟨_,p,_,f,m,_⟩:=h2;have s:qA zU b.1.2<xc:=by
  rw[n,qE zU ((qQ k h).2.trans (by unfold xc;norm_num))];exact(qQ k h).2
 have r:qA zS b.1.2<xc:=by rw[m,qE zS (f.trans (by unfold xc;norm_num))];exact f
 have l:=q0 b.1.2;unfold xc at s r;linarith only[s,r,l]
private lemma wE {g : ℕ} {a b c : vS g} (h1 : wv g a b) (h2 : wv g a c) :
 b=c:=by
 obtain⟨r,h,_,l,n,hb⟩:=h1;obtain⟨q,f,_,k,m,x⟩:=h2;have p:(xc:ℝ)<1/2:=by unfold xc;norm_num
 have s:h=f:=xs (l.trans p) (k.trans p) (n.symm.trans m)
 exact sEx (pEx (Fin.ext (by omega)) (by rw[hb,x,s]))
private lemma wM {g : ℕ} {a b c : vS g} (h1 : wv g a c) (h2 : wv g b c) :
 a=b:=by
 obtain⟨z,l,h,n,ha,r⟩:=h1;obtain⟨y,k,f,m,hb,q⟩:=h2;have x:(xc:ℝ)<1/2:=by unfold xc;norm_num
 have p:=xs ((qQ h n).2.trans x) ((qQ f m).2.trans x) (r.symm.trans q)
 have s:(0:ℝ)<zE:=by unfold zE;norm_num
 have F:l=k:=by
  have E:=x6 (norm_ne_zero_iff.mp (lt_trans s h).ne')
  have B:=x6 (norm_ne_zero_iff.mp (lt_trans s f).ne');rw[←E,←B,p]
 exact sEx (pEx (Fin.ext (by omega)) (by rw[ha,hb,F]))
private def wx (g : ℕ) : Setoid (vS g) where
 r a b:=a=b∨wv g a b∨wv g b a
 iseqv :=⟨fun _=>inl rfl,fun h=>by
    rcases h with rfl | h | h
    · exact inl rfl
    · exact inr (inr h)
    · exact inr (inl h),
   fun h1 h2=>by
    rcases h1 with rfl | h1 | h1;· exact h2
    · rcases h2 with rfl | h2 | h2
      · exact inr (inl h1)
      · exact(jV h1 h2).elim
      · exact inl (wM h1 h2)
    · rcases h2 with rfl | h2 | h2
      · exact inr (inr h1)
      · exact inl (wE h1 h2)
      · exact(jV h2 h1).elim⟩
private def qy (g : ℕ) : Type := Quotient (wx g)
private instance instTopGSurf (g : ℕ) : TpS (qy g) := inferInstanceAs (TpS (Quotient (wx g)))
private def vW {g : ℕ} (a : vS g) : qy g := Quotient.mk (wx g) a
private lemma wn {g : ℕ} {a b : vS g} (c : a.1.1 = b.1.1)
 (heq : vW a = vW b) : a.1.2 = b.1.2 := by
 rcases Quotient.exact heq with h | ⟨f,_⟩ | ⟨f,_⟩
 · exact cAg (fun z:vS g=>z.1.2) h
 · exfalso;have:=cAg Fin.val c;omega
 · exfalso;have:=cAg Fin.val c;omega
private lemma jA {g : ℕ} {a b : vS g} (Y : wv g a b) {U : Set (vS g)} (hU : IsOpen U) :
 (b∈U→∃ V ∈ 𝓝 a,∀ N∈V,∃ M∈U,wv g N M) ∧
 (a∈U→∃ V ∈ 𝓝 b,∀ M∈V,∃ N∈U,wv g N M):=by
 obtain⟨m,l,h,r,ha,hb⟩:=Y;have s:(0:ℝ)<zE:=by unfold zE;norm_num
 obtain⟨p,q,rfl⟩:=isOpen_induced_iff.mp hU;have B:∀(k:Fin (max g 1)) (c:E2) (_:c=zS∨c=zU) {w:E2},
  zE<‖w‖→‖w‖ < xc→qP g k (qd (c+w)):=fun k c hc {w} h1 h2=>by
  have hd:=qE c (h2.trans (by unfold xc;norm_num));have hs:=q0 (qd (c+w));have E:‖w‖ < 1/16:=h2
  rcases hc with rfl | rfl
  · exact⟨fun _=>by change 1/64<_;linarith only[hd,E,hs],fun _=>hd.symm▸h1⟩
  · exact⟨fun _=>hd.symm▸h1,fun _=>by change 1/64<_;linarith only[hd,E,hs]⟩
 have n:∀(x y:vS g) (G F f:E2),zE<‖f‖→‖f‖ < xc→x.1.2=qd (G+f)→y.1.2=qd (F+zl f) →
  y.1∈p→∃ V∈𝓝 x,∀ x'∈V,∃ u:E2,(zE<‖u‖∧‖u‖ < xc) ∧
   x'.1.1=x.1.1∧x'.1.2=qd (G+u)∧(y.1.1,qd (F+zl u))∈p :=
  fun x y G F f z P hx hy O=>by
   have hc:ContinuousAt (fun u=>(y.1.1,qd (F+zl u))) f:=ca0.prodMk
    (continuous_quot_mk.continuousAt.comp (ca0.add
     (zY (norm_ne_zero_iff.mp (s.trans z).ne')).2.continuousAt))
   obtain⟨ε,hε,Q⟩:=Metric.eventually_nhds_iff_ball.mp (inter_mem
    (inter_mem ((isOpen_lt cc0 continuous_norm).mem_nhds z)
     ((isOpen_lt continuous_norm cc0).mem_nhds P))
    (hc.preimage_mem_nhds (q.mem_nhds (by
     have he:y.1=(y.1.1,qd (F+zl f)):=pEx rfl hy;rwa[←he]))))
   exact⟨Subtype.val ⁻¹' ({x.1.1}×ˢ(qd '' ((G + ·) '' ball f ε))),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (prod_mem_nhds
     ((isOpen_discrete _).mem_nhds rfl) ((xk _ ((isOpenMap_add_left G) _
      iOB)).mem_nhds ⟨_,⟨f,mBS hε,rfl⟩,hx.symm⟩)),
    fun x' ⟨hk,_,⟨u,hu,rfl⟩,hpt⟩ =>
     let ⟨h12,hU'⟩:=Q u hu;⟨u,h12,mem_singleton_iff.mp hk,hpt.symm,hU'⟩⟩
 refine⟨fun S=>?_,fun aa=>?_⟩
 · obtain⟨V,hV,hf⟩:=n a b zS zU l h r ha hb S
   exact⟨V,hV,fun N ab=>let ⟨u,⟨h1,h2⟩,hk,hp,hU'⟩:=hf N ab
    ⟨⟨_,B _ _ (inr rfl) (qQ h1 h2).1 (qQ h1 h2).2⟩,hU',hk▸m,u,h1,h2,hp,rfl⟩⟩
 · obtain⟨V,hV,hf⟩:=n b a zU zS (zl l) (qQ h r).1 (qQ h r).2 hb
    (by rwa[x6 (norm_ne_zero_iff.mp (s.trans h).ne')]) aa
   exact⟨V,hV,fun M X=>let ⟨u,⟨h1,h2⟩,hk,hp,hU'⟩:=hf M X
    ⟨⟨_,B _ _ (inl rfl) (qQ h1 h2).1 (qQ h1 h2).2⟩,hU',hk▸m,zl u,(qQ h1 h2).1,(qQ h1 h2).2,rfl,
     by rwa[x6 (norm_ne_zero_iff.mp (s.trans h1).ne')]⟩⟩
private lemma kY (g : ℕ) : IsOpenMap (vW (g := g)) := fun U hU => by
 change IsOpen (vW ⁻¹' (vW '' U));rw[isOpen_iff_mem_nhds];intro a ⟨b,hbU,hab⟩
 rcases Quotient.exact hab with rfl | h | h
 · exact mem_of_superset (hU.mem_nhds hbU) fun k f=>⟨k,f,rfl⟩
 · obtain⟨V,l,c⟩:=(jA h hU).2 hbU;exact mem_of_superset l fun k f =>
    let ⟨b',hb',h'⟩:=c k f;⟨b',hb',qSd (inr (inl h'))⟩
 · obtain⟨V,l,c⟩:=(jA h hU).1 hbU;exact mem_of_superset l fun k f =>
    let ⟨b',hb',h'⟩:=c k f;⟨b',hb',qSd (inr (inr h'))⟩
private lemma jS (g : ℕ) : IsClosed {z : vS g × vS g | wv g z.1 z.2} := by
 rw[←isOpen_compl_iff,isOpen_iff_mem_nhds];intro ⟨a,b⟩ hnot;have x:(xc:ℝ)<1/2:=by unfold xc;norm_num
 have h:(0:ℝ)<zE:=by unfold zE;norm_num
 by_cases k:a.1.1.1+1=b.1.1.1
 · have U:zE<qA zS a.1.2:=a.2.2 (by have:=b.1.1.2;omega);have s:zE<qA zU b.1.2:=b.2.1 (by omega)
   rcases lt_trichotomy (qA zS a.1.2) xc with P | heq | hgt
   · obtain⟨w,y,r,f⟩:=ke P;have c:zE<‖w‖:=y.symm▸U
     have M:b.1.2≠qd (zU+zl w):=fun hb=>hnot ⟨k,w,c,r,f,hb⟩;obtain⟨Vb,U0,V,X,S,B,l⟩:=t2_separation M
     have Q:ContinuousAt (fun u:E2=>qd (zU+zl u)) w :=
      continuous_quot_mk.continuousAt.comp (ca0.add
       (zY (norm_ne_zero_iff.mp (lt_trans h c).ne')).2.continuousAt)
     obtain⟨Y,hε,n⟩:=Metric.eventually_nhds_iff_ball.mp (inter_mem
      ((isOpen_lt continuous_norm cc0).mem_nhds r)
      (Q.preimage_mem_nhds (X.mem_nhds B)))
     let Wa:Set qr:=qd '' ((zS + ·) '' ball w Y)
     have q:IsOpen Wa:=xk _ ((isOpenMap_add_left zS) _ iOB)
     refine mem_of_superset (prod_mem_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (prod_mem_nhds univ_mem
       (q.mem_nhds ⟨zS+w,⟨w,mBS hε,rfl⟩,f.symm⟩)))
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
       (prod_mem_nhds univ_mem (V.mem_nhds S)))) ?_
     intro ⟨a',b'⟩ ⟨⟨_,_,⟨u,hu,rfl⟩,ha'⟩,⟨_,hb'⟩⟩ ⟨_,u',_,hu'2,ha'2,hb'2⟩;obtain⟨F,G⟩:=n u hu
     have E:u=u':=xs (F.trans x) (hu'2.trans x) (ha'.trans ha'2)
     exact disjoint_left.mp l hb' (hb'2.symm▸E▸G)
   · let m:ℝ:=(zE+min xc (qA zU b.1.2))/2;have p:zE<m:=by
      have:=lt_min (show zE<xc by unfold zE xc;norm_num) s
      dsimp[m];linarith only[this]
     have O:m<qA zU b.1.2:=by have:=min_le_right xc (qA zU b.1.2);dsimp[m];linarith only[this,s]
     have N:qk^2/m<xc:=by
      rw[div_lt_iff₀ (lt_trans h p),
       show qk^2=xc*zE by unfold qk xc zE;norm_num]
      exact mul_lt_mul_of_pos_left p (by unfold xc;norm_num)
     refine mem_of_superset (prod_mem_nhds ((isOpen_lt cc0 ((xo zS).comp
       (cf2.comp csv))).mem_nhds (heq.symm▸N))
      ((isOpen_lt cc0 ((xo zU).comp (cf2.comp csv))).mem_nhds O)) ?_
     intro ⟨a',b'⟩ ⟨ha',hb'⟩ ⟨_,w,c,hw2,f,hbw⟩;change qk^2/m<qA zS a'.1.2 at ha'
     change m<qA zU b'.1.2 at hb';rw[f,qE zS (hw2.trans x)] at ha'
     rw[hbw,qE zU ((qQ c hw2).2.trans x),kw (norm_ne_zero_iff.mp (lt_trans h c).ne')] at hb'
     have h1:=(div_lt_iff₀ (lt_trans h p)).mp ha';have h2:=(lt_div_iff₀ (lt_trans h c)).mp hb'
     rw[mul_comm] at h1;linarith only[h1,h2]
   · refine mem_of_superset (prod_mem_nhds ((isOpen_lt cc0 ((xo zS).comp
       (cf2.comp csv))).mem_nhds hgt) univ_mem) ?_
     intro ⟨a',_⟩ ⟨ha',_⟩ ⟨_,w,_,hw2,f,_⟩;change xc<qA zS a'.1.2 at ha'
     rw[f,qE zS (hw2.trans x)] at ha';linarith only[ha',hw2]
 · refine mem_of_superset (prod_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
     (prod_mem_nhds ((isOpen_discrete ({a.1.1}:Set _)).mem_nhds rfl) univ_mem))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds
     (prod_mem_nhds ((isOpen_discrete ({b.1.1}:Set _)).mem_nhds rfl) univ_mem))) ?_
   intro ⟨a',b'⟩ ⟨⟨ha',_⟩,⟨hb',_⟩⟩ ⟨hi,_⟩
   rw[mem_singleton_iff.mp ha',mem_singleton_iff.mp hb'] at hi;exact k hi
private instance instT2GSurf (g : ℕ) : T2Space (qy g):=by
 refine⟨fun p q f=>?_⟩
 obtain⟨a,rfl⟩:=qRp p;obtain⟨b,rfl⟩:=qRp q;have k:IsClosed {z:vS g×vS g | (wx g).r z.1 z.2} :=
  isClosed_diagonal.union ((jS g).union ((jS g).preimage csw))
 obtain⟨U,V,hU,x,n,l,c⟩ :=isOpen_prod_iff.mp k.isOpen_compl a b fun h=>f (qSd h)
 refine⟨vW '' U,vW '' V,kY g U hU,kY g V x,⟨a,n,rfl⟩,⟨b,l,rfl⟩,disjoint_left.mpr ?_⟩
 rintro _ ⟨a',s,rfl⟩ ⟨b',m,heq⟩;exact c (mk_mem_prod s m) (Quotient.exact heq.symm)
private instance instCompactGSurf (g : ℕ) : CpS (qy g):=by
 let K_:Set (Fin (max g 1)×qr) :={q | (0<q.1.1→qk≤qA zU q.2)∧(q.1.1+1<max g 1→qk≤qA zS q.2)}
 have m:∀(P:Fin (max g 1)→Prop) (c:E2),
  IsClosed {q:Fin (max g 1)×qr | P q.1→qk≤qA c q.2}:=fun P c =>
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun⟨k,p⟩ h=>by
   have n:P k:=of_not_not fun hn=>h fun h'=>(hn h').elim
   have hp:qA c p<qk:=lt_of_not_ge fun S=>h fun _=>S
   exact mem_of_superset (prod_mem_nhds ((isOpen_discrete ({k}:Set _)).mem_nhds rfl)
    ((isOpen_lt (xo c) cc0).mem_nhds hp))
    fun q ⟨U,Q⟩ (z:P q.1→qk≤qA c q.2) =>not_lt_of_ge (z (by rwa[mem_singleton_iff.mp U])) Q)
 have aa:IsClosed K_:=(m (fun k=>0<k.1) zU).inter (m (fun k=>k.1+1<max g 1) zS)
 have B:(zE:ℝ)<qk:=by unfold zE qk;norm_num
 have y:∀ q∈K_,qP g q.1 q.2:=fun q ⟨h1,h2⟩ =>⟨fun n=>lLe B (h1 n),fun n=>lLe B (h2 n)⟩
 let f:K_→qy g:=fun q=>vW ⟨q.1,y q.1 q.2⟩;have Y:Continuous f :=continuous_quot_mk.comp (cSMk csv _)
 refine⟨?_⟩
 rw[show(univ:Set (qy g))=f '' univ from(Set.eq_univ_of_forall fun p=>by
  obtain⟨a,rfl⟩:=qRp p;have V:(xc:ℝ)<1/2:=by unfold xc;norm_num
  have E:(0:ℝ)<zE:=by unfold zE;norm_num
  have F:∀(r w:E2),zE<‖w‖→‖w‖ < qk →qk≤qA r (qd (r+zl w)) ∧∀ d:E2,(r=zS∧d=zU∨r=zU∧d=zS) →
    qk≤qA d (qd (r+zl w)):=fun r w b l=>by
   have G:‖zl w‖ < xc:=(qQ b (l.trans (by unfold qk xc;norm_num))).2
   have h0:0<‖w‖:=lt_trans E b;have M:=qE r (G.trans V)
   refine⟨M.symm▸by
    rw[kw (norm_ne_zero_iff.mp h0.ne'),le_div_iff₀ h0,sq];exact mlL l.le (by unfold qk;norm_num),
    fun d hd=>by
     have hs:=q0 (qd (r+zl w));have X:‖zl w‖ < 1/16:=G;change (1/32:ℝ)≤_
     rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>linarith only[hs,M,X]⟩
  by_cases hL:0<a.1.1.1∧qA zU a.1.2<qk
  · obtain⟨w,s,l,x⟩:=ke hL.2;have b:zE<‖w‖:=s.symm▸a.2.1 hL.1;have O:=F zS w b l
    have N:=qQ b (l.trans (by unfold qk xc;norm_num))
    exact⟨⟨(⟨a.1.1.1-1,by omega⟩,qd (zS+zl w)),fun _=>O.2 zU (inl ⟨rfl,rfl⟩),fun _=>O.1⟩,mem_univ _,
     qSd (inr (inl ⟨by
      dsimp;omega,zl w,N.1,N.2,rfl,
      by rw[x6 (norm_ne_zero_iff.mp (lt_trans E b).ne'),x]⟩))⟩
  by_cases hR:a.1.1.1+1<max g 1∧qA zS a.1.2<qk
  · obtain⟨w,s,l,x⟩:=ke hR.2;have b:zE<‖w‖:=s.symm▸a.2.2 hR.1;have O:=F zU w b l
    exact⟨⟨(⟨a.1.1.1+1,hR.1⟩,qd (zU+zl w)),fun _=>O.1,fun _=>O.2 zS (inr ⟨rfl,rfl⟩)⟩,mem_univ _,
     (qSd (inr (inl ⟨rfl,w,b,l.trans (by unfold qk xc;norm_num),x,rfl⟩))).symm⟩
  · exact⟨⟨a.1,fun n=>le_of_not_gt fun h=>hL ⟨n,h⟩,
     fun n=>le_of_not_gt fun h=>hR ⟨n,h⟩⟩,mem_univ _,rfl⟩).symm]
 exact(isCompact_iff_isCompact_univ.mp aa.isCompact).image Y
private lemma vF {x : E2} {r : ℝ} (f : |x 0 - (round (x 0) : ℤ)| ≤ r)
 {c : E2} (h : c 0 = 1 / 2) : 1 / 2 - r ≤ qA c (qd x) := by
 have a:=qg (qG (x-c)) 0;change |x 0-c 0-(round (x 0-c 0):ℤ)|≤qA c (qd x) at a;rw[h] at a
 have g:=zC (round (x 0)-round (x 0-1/2))
 have b:=abs_add_le (-(x 0-1/2-(round (x 0-1/2):ℤ))) (x 0-(round (x 0):ℤ))
 rw[abs_neg,show -(x 0-1/2-(round (x 0-1/2):ℤ))+(x 0-(round (x 0):ℤ)) =
  1/2-((round (x 0)-round (x 0-1/2):ℤ):ℝ) by push_cast;ring] at b
 linarith only[a,g,f,b]
private lemma vv (g : ℕ) (k : Fin (max g 1)) (x : E2)
 (a : |x 0 - (round (x 0) : ℤ)| ≤ 3 / 8) : qP g k (qd x) :=
 ⟨fun _=>lLe (by unfold zE;norm_num) (vF a rfl),fun _=>lLe (by unfold zE;norm_num) (vF a rfl)⟩
private def kn (g : ℕ) (k : Fin (max g 1)) : qy g := vW ⟨(k,qd 0),vv g k 0 (by simp;norm_num)⟩
private lemma zR (g : ℕ) (a : vS g) :
 Joined (kn g a.1.1) (vW a):=by
 obtain⟨k,z⟩:=qRp a.1.2;let x:E2:=e2 (Int.fract (k 0)) (Int.fract (k 1))
 have F:qd x=a.1.2:=z.symm▸qh.mpr
  ⟨-⌊k 0⌋,-⌊k 1⌋,qf (by simp only[x,qa,pSA,cons_val_zero,cast_neg];rw[Int.fract];ring)
   (by simp only[x,qa,pSA,cons_val_one,cast_neg,cons_val_zero];rw[Int.fract];ring)⟩
 have m:0≤x 0∧x 0≤1:=⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩;let l:ℝ:=if x 0≤1/2 then 0 else 1
 have p:∀ t∈Icc (0:ℝ) 1,
  qP g a.1.1 (qd (e2 ((1-t)*l+t*x 0) (x 1))):=fun t y=>by
  have q:∀ c:E2,c 0=1/2 →
   qA c a.1.2≤qA c (qd (e2 ((1-t)*l+t*x 0) (x 1))):=fun c M=>by
   set f:=(1-t)*l+t*x 0;have G:(x 0-1/2)^2≤(f-1/2)^2:=by
    by_cases b:x 0≤1/2
    · have r:f≤x 0:=by dsimp[f,l];rw[if_pos b];linarith only[mlN (sub_nonneg.mpr y.2) m.1]
      exact sq_le_sq.mpr (by
       rw[abs_of_nonpos (by linarith only[b]),
       abs_of_nonpos (by linarith only[r,b])];linarith only[r])
    · have r:x 0≤f:=by
       dsimp[f,l];rw[if_neg b];linarith only[mlN (sub_nonneg.mpr y.2) (sub_nonneg.mpr m.2)]
      exact sq_le_sq.mpr (by
       rw[abs_of_nonneg (by linarith only[b]),
       abs_of_nonneg (by linarith only[r,b])];linarith only[r])
   rw[←F];change ‖qG (x-c)‖≤‖qG (e2 f (x 1)-c)‖;rw[zF,zF];refine srL ?_
   simp only[qG,pSA,cons_val_zero,cons_val_one]
   by_cases hlt : |f-1/2| < 1/2
   · have V : |x 0-1/2| < 1/2:=by
      have b:=srL G;rw[sqrt_sq_eq_abs,sqrt_sq_eq_abs] at b;exact b.trans_lt hlt
     have r1:round (x 0-1/2)=0:=qs (by rwa[Int.cast_zero,sub_zero])
     have Y:round (f-1/2)=0:=qs (by rwa[Int.cast_zero,sub_zero])
     rw[M,r1,Y];simp only[Int.cast_zero,sub_zero];linarith only[G]
   · have N:0≤f∧f≤1:=by
      dsimp[f,l];split_ifs
      · exact⟨by
         linarith only[mlN y.1 m.1],
         by linarith only[mul_le_of_le_one_right y.1 m.2,y.2]⟩
      · exact⟨by
         linarith only[mlN y.1 m.1,y.2],
         by linarith only[mul_le_of_le_one_right y.1 m.2]⟩
     have s:f=0∨f=1:=by
      rcases le_abs.mp (le_of_not_gt hlt) with h | h
      · exact inr (by linarith only[h,N.2])
      · exact inl (by linarith only[h,N.1])
     have X:(1/2:ℝ)≤|f-c 0-(round (f-c 0):ℤ)|:=by
      rw[M];rcases s with E | B
      · rw[E,zero_sub,show -(1/2:ℝ)-(round (-(1/2:ℝ)):ℤ) =
         -(1/2-(-(round (-(1/2:ℝ))):ℤ)) by push_cast;ring,abs_neg]
        exact zC _
      · rw[B,show(1:ℝ)-1/2=1/2 by norm_num];exact zC _
     have P:(x 0-c 0-(round (x 0-c 0):ℤ))^2≤(1/2)^2 :=
      sq_le_sq.mpr (by rw[abs_of_pos (by norm_num:(0:ℝ)<1/2)];exact abs_sub_round _)
     have O:(1/2:ℝ)^2≤(f-c 0-(round (f-c 0):ℤ))^2 :=
      sq_le_sq.mpr (by rwa[abs_of_pos (by norm_num:(0:ℝ)<1/2)])
     linarith only[P,O]
  exact⟨fun U=>lLe (a.2.1 U) (q zU rfl),fun U=>lLe (a.2.2 U) (q zS rfl)⟩
 have s : |l-(round l:ℤ)|≤3/8:=by dsimp[l];split_ifs<;>norm_num
 have S:Joined (kn g a.1.1) (vW ⟨(a.1.1,qd (e2 l (x 1))),vv g a.1.1 _ (by simpa using s)⟩) :=⟨{
    toFun:=fun t=>vW ⟨(a.1.1,qd (e2 l ((t:ℝ)*x 1))),vv g a.1.1 _ (by simpa using s)⟩
    continuous_toFun:=continuous_quot_mk.comp (cSMk
     (cc0.prodMk (continuous_quot_mk.comp ((qC (n:=∞) cd0
      (cdi.mul cd0)).continuous.comp csv))) _) },
   by
    change vW _=kn g a.1.1;unfold kn;congr 1;apply sEx
    refine pEx rfl ?_;simp only[Icc.coe_zero,zero_mul];dsimp[l];split_ifs
    · exact cAg qd (qf rfl rfl)
    · exact qh.mpr ⟨1,0,qf (by simp[qa]) (by simp[qa])⟩,
   by simp⟩
 have Q:Joined (vW ⟨(a.1.1,qd (e2 l (x 1))),vv g a.1.1 _ (by simpa using s)⟩) (vW a) :=⟨{
    toFun:=fun t=>vW ⟨(a.1.1,qd (e2 ((1-(t:ℝ))*l+(t:ℝ)*x 0) (x 1))),p t.1 t.2⟩
    continuous_toFun:=continuous_quot_mk.comp (cSMk
     (cc0.prodMk (continuous_quot_mk.comp ((qC (n:=∞)
      (((cd0.sub cdi).mul cd0).add (cdi.mul cd0)) cd0).continuous.comp
      csv))) _) },
   by simp,
   by
    change vW _=vW a;congr 1;apply sEx;refine pEx rfl ?_
    simp only[Icc.coe_one,sub_self,zero_mul,one_mul,zero_add];exact(cAg qd (qf rfl rfl)).trans F⟩
 exact S.trans Q
private instance instConnectedGSurf (g : ℕ) : CnS (qy g):=by
 let M:Fin (max g 1):=⟨0,by omega⟩;have k:∀ m:ℕ,(G:m<max g 1)→Joined (kn g M) (kn g ⟨m,G⟩):=by
  intro m;induction m with
  | zero=>intro _;exact Joined.refl _
  | succ j Q =>
    intro G;let E:Fin (max g 1):=⟨j,by omega⟩;let B:Fin (max g 1):=⟨j+1,G⟩;let c:E2:=e2 qk 0
    have s:‖c‖=qk:=by rw[zF];simp[c,sqrt_sq (show(0:ℝ)≤qk by unfold qk;norm_num)]
    have x:zE<‖c‖:=by rw[s];unfold zE qk;norm_num
    have f:‖c‖ < xc:=by rw[s];unfold qk xc;norm_num
    have y:zl c=c:=qf (by simp only[zl,s];simp[c,qk]) (by simp[zl,c])
    have N:(xc:ℝ)<1/2:=by unfold xc;norm_num
    have l:qP g E (qd (zS+c)):=by
     have O:=qE zS (f.trans N);have F:=q0 (qd (zS+c));have h:‖c‖ < 1/16:=by unfold xc at f;exact f
     exact⟨fun _=>by unfold zE;linarith only[O,h,F],fun _=>O.symm▸x⟩
    have n:qP g B (qd (zU+c)):=by
     have P:=qE zU (f.trans N);have F:=q0 (qd (zU+c));have h:‖c‖ < 1/16:=by unfold xc at f;exact f
     exact⟨fun _=>P.symm▸x,fun _=>by unfold zE;linarith only[P,h,F]⟩
    have r:vW ⟨(E,qd (zS+c)),l⟩=vW ⟨(B,qd (zU+c)),n⟩ :=
     qSd (inr (inl ⟨rfl,c,x,f,rfl,by rw[y]⟩))
    exact((Q (by omega)).trans (zR g ⟨(E,_),l⟩)).trans (r▸(zR g ⟨(B,_),n⟩).symm)
 have z:PathConnectedSpace (qy g) :=
  ⟨⟨kn g M⟩,fun p q=>by
   obtain⟨a,rfl⟩:=qRp p;obtain⟨b,rfl⟩:=qRp q
   exact(((k a.1.1.1 a.1.1.2).trans (zR g a)).symm).trans ((k b.1.1.1 b.1.1.2).trans (zR g b))⟩
 exact @PathConnectedSpace.connectedSpace (qy g) _ z
private def wD (g : ℕ) (k : Fin (max g 1)) (x : E2) (b : ℝ)
 (a : ∀ y ∈ ball x b, qP g k (qd y)) (y : E2) : qy g :=
by classical exact if hy:y∈ball x b then vW ⟨(k,qd y),a y hy⟩ else kn g k
private def qq (g : ℕ) (k : Fin (max g 1)) (x : E2) (n : ℝ)
 (Q : n ≤ 1 / 4) (h : ∀ y ∈ ball x n, qP g k (qd y)) :
 OPH (qy g) E2 :=
 let l:=wD g k x n h
 have Y:InjOn l (ball x n):=fun s h₁ m h₂ heq=>by
  have e1:l s=vW ⟨(k,qd s),h s h₁⟩:=dif_pos h₁;have e2:l m=vW ⟨(k,qd m),h m h₂⟩:=dif_pos h₂
  rw[e1,e2] at heq;have ht:qd s=qd m:=wn (a:=⟨(k,qd s),h s h₁⟩) (b:=⟨(k,qd m),h m h₂⟩) rfl heq
  have d1:‖s-x‖ < n:=by simpa[dEq] using h₁
  have d2:‖m-x‖ < n:=by simpa[dEq] using h₂
  have ab:=norm_sub_le (s-x) (m-x);rw[show(s-x)-(m-x)=s-m by abel] at ab
  have hn:‖s-m‖ < 1/2:=by linarith only[ab,d1,d2,Q]
  exact sub_eq_zero.mp (xs (c:=m) (w₁:=s-m) (w₂:=0) hn
   (by rw[norm_zero];norm_num) (by simpa using ht))
 have B:∀ V⊆ball x n,IsOpen V→IsOpen (l '' V):=fun V P ap=>by
  let W_:Set (vS g):=Subtype.val ⁻¹' ({k}×ˢ(qd '' V))
  have an:IsOpen W_ :=((isOpen_discrete _).prod (xk V ap)).preimage csv;have heq:l '' V=vW '' W_:=by
   ext p;constructor
   · rintro⟨y,f,rfl⟩;have ey:l y=vW ⟨(k,qd y),h y (P f)⟩:=dif_pos (P f)
     exact ey▸⟨⟨(k,qd y),h y (P f)⟩,⟨rfl,y,f,rfl⟩,rfl⟩
   · rintro⟨a,⟨hk,y,f,ag⟩,rfl⟩;refine⟨y,f,?_⟩
     have ey:l y=vW ⟨(k,qd y),h y (P f)⟩:=dif_pos (P f)
     rw[ey];congr 1;exact sEx (pEx (mem_singleton_iff.mp hk).symm ag)
  rw[heq];exact kY g W_ an
 let φ:qy g→E2:=invFunOn l (ball x n)
 have E:∀{y},y∈ball x n→φ (l y)=y:=fun f =>Y (invFunOn_mem ⟨_,f,rfl⟩) f (invFunOn_eq ⟨_,f,rfl⟩)
 {
  toFun:=φ
  invFun:=l
  source:=l '' ball x n
  target:=ball x n
  map_source':=fun _ ⟨y,f,hp⟩=>by rw[←hp];exact(E f).symm▸f
  map_target':=fun y f=>⟨y,f,rfl⟩
  left_inv':=fun _ ⟨y,f,hp⟩=>by rw[←hp];exact cAg l (E f)
  right_inv':=fun y f=>E f
  open_source:=B _ Subset.rfl iOB
  open_target:=iOB
  continuousOn_toFun:=fun _ ⟨y,f,hp⟩=>by
   rw[←hp];refine ContinuousAt.continuousWithinAt (continuousAt_def.mpr fun V P=>?_)
   obtain⟨V0,N,aq,ae⟩:=_root_.mem_nhds_iff.mp P;have S:y∈V0:=by have he:φ (l y)=y:=E f;rwa[he] at ae
   refine mem_of_superset ((B _ inter_subset_right
    (aq.inter iOB)).mem_nhds ⟨y,⟨S,f⟩,rfl⟩) ?_
   rintro _ ⟨z,⟨ad,F⟩,rfl⟩;change φ (l z)∈V;rw[E F];exact N ad
  continuousOn_invFun:=fun y f =>
   ContinuousAt.continuousWithinAt (continuousAt_def.mpr fun W_ hW=>by
    obtain⟨W0,M,ao,hpW⟩:=_root_.mem_nhds_iff.mp hW
    have h1:IsOpen (Subtype.val '' (vW ⁻¹' W0):Set (Fin (max g 1)×qr)) :=
     (isOpen_iff_mem_nhds.mpr fun⟨k',p'⟩ ⟨a,ha,he⟩=>by
      rcases a with ⟨⟨_,_⟩,ac⟩;cases he;obtain⟨O,ar,G⟩:=isOpen_induced_iff.mp (ao.preimage cqm)
      have am:(k',p')∈O:=by have:(⟨(k',p'),ac⟩:vS g)∈Subtype.val ⁻¹' O:=G▸ha;exact this
      have X:IsOpen {q:Fin (max g 1)×qr | qP g q.1 q.2} :=
       isOpen_iff_mem_nhds.mpr fun⟨j,r⟩ hjr=>mem_of_superset
        (prod_mem_nhds ((isOpen_discrete ({j}:Set _)).mem_nhds rfl) ((km g j).mem_nhds hjr))
        fun⟨j',r'⟩ ⟨aj,ah⟩=>by change qP g j' r';rw[show j'=j from mem_singleton_iff.mp aj];exact ah
      exact mem_of_superset ((ar.inter X).mem_nhds ⟨am,ac⟩) fun q ⟨ai,U⟩=>⟨⟨q,U⟩,G▸ai,rfl⟩)
    have h2:IsOpen {z:E2 | (k,qd z)∈Subtype.val '' (vW ⁻¹' W0)} :=
     h1.preimage (cc0.prodMk cqm)
    have af:y∈ball x n ∩ {z:E2 | (k,qd z)∈Subtype.val '' (vW ⁻¹' W0)} :=⟨f,⟨(k,qd y),h y f⟩,by
      have ey:l y=vW ⟨(k,qd y),h y f⟩:=dif_pos f;change vW ⟨(k,qd y),h y f⟩∈W0;rwa[←ey],rfl⟩
    refine mem_of_superset ((iOB.inter h2).mem_nhds af) ?_
    rintro z ⟨F,a,al,ak⟩;have ez:l z=vW ⟨(k,qd z),h z F⟩:=dif_pos F
    have aa:a=⟨(k,qd z),h z F⟩:=sEx ak;exact M (ez.symm▸aa▸al)) }
private lemma qX {g : ℕ} {k : Fin (max g 1)} {x : E2} {a : ℝ}
 {hδ1 : a ≤ 1 / 4} {hok : ∀ y ∈ ball x a, qP g k (qd y)}
 {y : E2} (b : y ∈ ball x a) :
 (qq g k x a hδ1 hok).symm y=vW ⟨(k,qd y),hok y b⟩:=by
 change wD g k x a hok y=_;unfold wD;exact dif_pos b
private lemma qi {g : ℕ} {k : Fin (max g 1)} {x : E2} {a : ℝ}
 {hδ1 : a ≤ 1 / 4} {hok : ∀ y ∈ ball x a, qP g k (qd y)} :
 (qq g k x a hδ1 hok).target=ball x a:=by
 unfold qq;rfl
private lemma kT (g : ℕ) (p : qy g) : ∃(k:Fin (max g 1)) (x:E2) (c:ℝ) (a:c≤1/4)
  (f:∀ y∈ball x c,qP g k (qd y)),
  0<c∧(qq g k x c a f).symm x=p:=by
 obtain⟨⟨⟨k,q⟩,hq⟩,rfl⟩:=qRp p;obtain⟨x,rfl⟩:=qRp q
 obtain⟨h,hε,b⟩:=oMp.mp ((km g k).preimage cqm) x hq
 exact⟨k,x,min h (1/4),min_le_right _ _,
  fun y l=>b (mem_ball.mpr (lLe (mem_ball.mp l) (min_le_left _ _))),
  lt_min hε (by norm_num),qX (mBS (lt_min hε (by norm_num)))⟩
private def qY (g : ℕ) (p : qy g) : Σ' (k:Fin (max g 1)) (x:E2) (b:ℝ) (a:b≤1/4),
  {c:∀ y∈ball x b,qP g k (qd y) //0<b∧(qq g k x b a c).symm x=p} :=
 let h1:=kT g p;let h2:=eCS h1;let h3:=eCS h2
 let h4:=eCS h3;let f:=eCS h4
 ⟨Exists.choose h1,Exists.choose h2,Exists.choose h3,Exists.choose h4,
  Exists.choose f,eCS f⟩
private instance instChartedGSurf (g : ℕ) : ChS E2 (qy g) where
 atlas:={e | ∃ k x c a b,e=qq g k x c a b}
 chartAt p:=let d:=qY g p;qq g d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1
 mem_chart_source p:=by
  let d:=qY g p
  have f:=(qq g d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1).map_target (qi.symm▸mBS d.2.2.2.2.2.1)
  rwa[d.2.2.2.2.2.2] at f
 chart_mem_atlas _:=⟨_,_,_,_,_,rfl⟩
private lemma vX {g : ℕ} {m l : Fin (max g 1)} {N M : E2} {P O : ℝ}
 {h1 : P ≤ 1 / 4} {q : ∀ y ∈ ball N P, qP g m (qd y)}
 {h2 : O ≤ 1 / 4} {p : ∀ y ∈ ball M O, qP g l (qd y)}
 {s : E2} (G : s ∈ ball N P)
 (ac : (qq g m N P h1 q).symm s ∈ (qq g l M O h2 p).source) :
 let n:=qq g m N P h1 q;let k:=qq g l M O h2 p
 (m=l∧∃ a b:ℤ,k∘n.symm =ᶠ[𝓝 s] fun z=>z+qa a b) ∨
 (m≠l∧∃ c r:E2,∃ B x a2 Y:ℤ,
  let w:=s-c+qa B x
  zE<‖w‖ ∧ ‖w‖ < xc ∧
  (m.1+1=l.1∧c=zS∧r=zU∨l.1+1=m.1∧c=zU∧r=zS) ∧
  (k∘n.symm =ᶠ[𝓝 s] fun z=>r+zl (z-c+qa B x)+qa a2 Y)):=by
 set n:=qq g m N P h1 q;set k:=qq g l M O h2 p;have E:k (n.symm s)∈ball M O:=qi▸k.map_source ac
 have heq:vW ⟨(m,qd s),q s G⟩=vW ⟨(l,qd (k (n.symm s))),p _ E⟩:=by
  rw[←qX (hδ1:=h1) (hok:=q) G,←qX (hδ1:=h2) (hok:=p) E];exact(k.left_inv ac).symm
 have af:(0:ℝ)<zE:=by unfold zE;norm_num
 have S:∀(c r u:E2),zE<‖u‖→‖u‖ < xc→qd s=qd (c+u) →qd (k (n.symm s))=qd (r+zl u) →
  (m.1+1=l.1∧c=zS∧r=zU∨l.1+1=m.1∧c=zU∧r=zS) →
  ∃ B x a2 Y:ℤ,zE<‖s-c+qa B x‖∧‖s-c+qa B x‖ < xc ∧
   (k∘n.symm =ᶠ[𝓝 s] fun z=>r+zl (z-c+qa B x)+qa a2 Y) :=
  fun c r u ae aj X ab ad=>by
   obtain⟨B,x,ah⟩:=qh.mp X.symm;obtain⟨a2,Y,ag⟩:=qh.mp ab;have hu:u=s-c+qa B x:=by rw[←ah];abel
   let F:E2→E2:=fun z=>r+zl (z-c+qa B x)+qa a2 Y
   have an:F s=k (n.symm s):=by dsimp only[F];rw[←hu,←ag];abel
   have ao:ContinuousAt F s:=(ca0.add (cAt (g:=zl)
    (f:=fun z=>z-c+qa B x) (zY (norm_ne_zero_iff.mp (af.trans (hu▸ae)).ne')).2.continuousAt
    ((continuousAt_id.sub ca0).add ca0))).add ca0
   have ai:Continuous (fun z:E2=>‖z-c+qa B x‖) :=
    continuous_norm.comp ((ci0.sub cc0).add cc0)
   refine⟨B,x,a2,Y,hu▸ae,hu▸aj,?_⟩
   filter_upwards[iOB.mem_nhds G,ao.preimage_mem_nhds (iOB.mem_nhds (an.symm▸E)),
    (isOpen_lt cc0 ai).mem_nhds (show zE<‖s-c+qa B x‖ from hu▸ae),
    (isOpen_lt ai cc0).mem_nhds (show ‖s-c+qa B x‖ < xc from hu▸aj)]
    with z hz1 hz2 hlo hhi
   have U:n.symm z=k.symm (F z):=by
    rw[qX (hδ1:=h1) (hok:=q) hz1,qX (hδ1:=h2) (hok:=p) hz2]
    have al:qd z=qd (c+(z-c+qa B x)) :=qh.mpr ⟨-B,-x,qf (by simp[qa];ring) (by simp[qa];ring)⟩
    have ak:qd (F z)=qd (r+zl (z-c+qa B x)) :=qh.mpr ⟨a2,Y,qf (by simp[F,qa]) (by simp[F,qa])⟩
    rcases ad with ⟨Q,rfl,rfl⟩ | ⟨Q,rfl,rfl⟩
    · exact qSd (inr (inl ⟨Q,_,hlo,hhi,al,ak⟩))
    · exact qSd (inr (inr ⟨Q,_,(qQ hlo hhi).1,(qQ hlo hhi).2,
       ak,by rwa[x6 (norm_ne_zero_iff.mp (af.trans hlo).ne')]⟩))
   change k (n.symm z)=F z;rw[U,k.right_inv (qi.symm▸hz2)]
 rcases Quotient.exact heq with h | ⟨Q,w,V,aa,X,ab⟩ | ⟨Q,w,V,aa,ab,X⟩
 · have hk:m=l:=cAg (fun z:vS g=>z.1.1) h;obtain⟨a,b,am⟩:=qh.mp (cAg (fun z:vS g=>z.1.2) h).symm
   refine inl ⟨hk,a,b,?_⟩
   filter_upwards[iOB.mem_nhds G,(continuousAt_id.add ca0).preimage_mem_nhds
    (iOB.mem_nhds ((show k (n.symm s)=s+qa a b by rw[←am];abel)▸E))]
    with z hz1 hz2
   have U:n.symm z=k.symm (z+qa a b):=by
    rw[qX (hδ1:=h1) (hok:=q) hz1,qX (hδ1:=h2) (hok:=p) (y:=z+qa a b) hz2]
    exact cAg vW (sEx (pEx hk (qh.mpr ⟨-a,-b,qf (by simp[qa]) (by simp[qa])⟩)))
   change k (n.symm z)=_;rw[U,k.right_inv (qi.symm▸hz2)]
 · obtain⟨B,x,a2,Y,h⟩:=S zS zU w V aa X ab (inl ⟨Q,rfl,rfl⟩)
   exact inr ⟨fun hk=>by change m.1+1=l.1 at Q;rw[hk] at Q;omega,
    zS,zU,B,x,a2,Y,h.1,h.2.1,inl ⟨Q,rfl,rfl⟩,h.2.2⟩
 · obtain⟨B,x,a2,Y,h⟩:=S zU zS (zl w) (qQ V aa).1 (qQ V aa).2 X
    (by rwa[x6 (norm_ne_zero_iff.mp (af.trans V).ne')]) (inr ⟨Q,rfl,rfl⟩)
   exact inr ⟨fun hk=>by change l.1+1=m.1 at Q;rw[hk] at Q;omega,
    zU,zS,B,x,a2,Y,h.1,h.2.1,inr ⟨Q,rfl,rfl⟩,h.2.2⟩
private instance instManifoldGSurf (g : ℕ) : IsManifold I2 ∞ (qy g):=by
 have G:HasGroupoid (qy g) (contDiffGroupoid ∞ I2) :={
   compatible:=by
    rintro U S ⟨Q,O,X,h1,q,rfl⟩ ⟨P,N,V,h2,p,rfl⟩
    have x:∀{k n:Fin (max g 1)} {c m:E2} {b h:ℝ} (a:b≤1/4) (r:∀ y∈ball c b,qP g k (qd y))
     (l:h≤1/4) (s:∀ y∈ball m h,qP g n (qd y)),
     ContDiffOn ℝ ∞ (qq g n m h l s ∘(qq g k c b a r).symm) ((qq g k c b a r).target ∩
       (qq g k c b a r).symm ⁻¹' (qq g n m h l s).source):=by
     intro k n c m b h a r l s y ⟨hy,hsrc⟩;have F:(0:ℝ)<zE:=by unfold zE;norm_num
     have M:ContDiffAt ℝ ∞ (qq g n m h l s ∘(qq g k c b a r).symm) y:=by
      rcases vX (qi▸hy) hsrc with ⟨_,_,_,E⟩ | ⟨_,B,_,a1,b1,_,_,hw1,_,_,E⟩
      · exact(contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq E
      · have Y:ContDiffAt ℝ ∞ (fun z:E2=>zl (z-B+qa a1 b1)) y :=
         ContDiffAt.comp (g:=zl) (f:=fun z=>z-B+qa a1 b1) y
          (zY (norm_ne_zero_iff.mp (lt_trans F hw1).ne')).2
          ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const)
        exact((contDiffAt_const.add Y).add contDiffAt_const).congr_of_eventuallyEq E
     exact M.contDiffWithinAt
    exact mem_groupoid_of_pregroupoid.mpr ⟨by
      simpa
       only[contDiffPregroupoid,OpenPartialHomeomorph.coe_trans,OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source,
      modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,id_comp,comp_id,
      preimage_id_eq,id_eq,range_id,inter_univ] using x h1 q h2 p,
      by simpa only[contDiffPregroupoid,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.coe_trans,
          OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
          OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
          modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,
          comp_id,preimage_id_eq,id_eq,range_id,inter_univ] using
          x h2 p h1 q⟩ }
 exact { toHasGroupoid:=G }
private def wt (t : ℝ) : ℝ := smoothTransition (1/2+t) /
  (smoothTransition (1/2+t)+smoothTransition (1/2-t))
private lemma w7 : ContDiff ℝ ∞ wt ∧ (∀ t, 0 ≤ wt t ∧ wt t ≤ 1) ∧
 (∀ t,wt (-t)=1-wt t)∧(∀ t,1/2≤t→wt t=1):=by
 have a:∀ t:ℝ,0<smoothTransition (1/2+t)+smoothTransition (1/2-t) :=
  fun t=>by
   by_cases b:0≤t
   · exact add_pos_of_pos_of_nonneg (smoothTransition.pos_of_pos (by linarith only[b]))
      (smoothTransition.nonneg _)
   · exact add_pos_of_nonneg_of_pos (smoothTransition.nonneg _)
      (smoothTransition.pos_of_pos (by linarith only[b]))
 refine⟨(qS.comp (cd0.add cdi)).div ((qS.comp (cd0.add cdi)).add
   (qS.comp (cd0.sub cdi))) fun t=>(a t).ne',
  fun t=>⟨dvN (smoothTransition.nonneg _) (a t).le,
   (div_le_one (a t)).mpr (le_add_of_nonneg_right (smoothTransition.nonneg _))⟩,
  fun t=>by
   unfold wt;rw[show 1/2 + -t=1/2-t by ring,show 1/2 - -t=1/2+t by ring]
   have c:smoothTransition (1/2-t)+smoothTransition (1/2+t)≠0:=by linarith only[a t]
   rw[add_comm (smoothTransition (1/2-t)),div_eq_iff (a t).ne']
   rw[sub_mul,one_mul,div_mul_cancel₀ _ (a t).ne'];ring,
  fun t b=>by
   unfold wt
   rw[smoothTransition.zero_of_nonpos (show 1/2-t≤0 by linarith only[b]),
    add_zero,div_self (smoothTransition.pos_of_pos (show 0<1/2+t by linarith only[b])).ne']⟩
private def xw (w : E2) : ℝ :=
 let a:=(w 0^2+w 1^2)/qk^2
 wt (a-a⁻¹)+(1-wt (a-a⁻¹))*a⁻¹^2
private lemma jU : (∀ w:E2,w≠0 → ContDiffAt ℝ ∞ xw w∧0<xw w) ∧ (∀ w:E2,(3/2)*qk≤‖w‖ → xw w=1) ∧
 (∀ w:E2,w≠0 → xw (zl w)*(qk^2/‖w‖ ^ 2)^2=xw w):=by
 have c:(0:ℝ)<qk^2:=by unfold qk;norm_num
 obtain⟨B,hbd,l,q⟩:=w7;refine⟨fun w g=>?_,fun w g=>?_,fun w g=>?_⟩
 · have b:0<w 0^2+w 1^2:=by rw[←qJ];exact sq_pos_of_pos (norm_pos_iff.mpr g)
   have f:=(div_pos b c).ne'
   have k:ContDiffAt ℝ ∞ (fun z:E2=>(z 0^2+z 1^2)/qk^2) w :=(((qc (n:=∞) 0).contDiffAt.pow 2).add
     ((qc (n:=∞) 1).contDiffAt.pow 2)).div_const _
   have x:=B.contDiffAt.comp w (k.sub (k.inv f))
   refine⟨x.add ((contDiffAt_const.sub x).mul ((k.inv f).pow 2)),?_⟩
   set a:=(w 0^2+w 1^2)/qk^2;have he:=hbd (a-a⁻¹)
   have E:0<a⁻¹^2:=sq_pos_of_pos (inv_pos.mpr (div_pos b c))
   by_cases h:wt (a-a⁻¹)≤1/2
   · exact add_pos_of_nonneg_of_pos he.1 (mul_pos (by linarith only[h]) E)
   · exact add_pos_of_pos_of_nonneg (by linarith only[h]) (mlN (sub_nonneg.mpr he.2) E.le)
 · have s:(9/4:ℝ)≤(w 0^2+w 1^2)/qk^2:=by
    rw[←qJ,le_div_iff₀ c];have y:=sq_le_sq' (by unfold qk at g ⊢;linarith only[g]) g
    linarith only[y]
   have r:((w 0^2+w 1^2)/qk^2)⁻¹≤4/9:=by simpa using inv_anti₀ (by norm_num:(0:ℝ)<9/4) s
   unfold xw;dsimp only;rw[q _ (by linarith only[s,r])];ring
 · have b:0<‖w‖:=norm_pos_iff.mpr g;have p:((zl w) 0^2+(zl w) 1^2)/qk^2 =((w 0^2+w 1^2)/qk^2)⁻¹:=by
    rw[←qJ,←qJ,kw g];have G:=b.ne';have F:=c.ne';field_simp[G,F]
   unfold xw;dsimp only;set a:=(w 0^2+w 1^2)/qk^2;rw[p,inv_inv,show a⁻¹-a=-(a-a⁻¹) by ring,l]
   have h1:(qk^2/‖w‖ ^ 2)^2=a⁻¹^2:=by dsimp only[a];rw[←qJ,inv_div]
   rw[h1];set e:=wt (a-a⁻¹);have m:a≠0:=(div_pos (by rw[←qJ];exact sq_pos_of_pos b) c).ne'
   field_simp[m];ring
private def xK (g : ℕ) (k : Fin (max g 1)) (x : E2) : ℝ :=
 if 0<k.1∧‖qG (x-zU)‖ < xc then xw (qG (x-zU))
 else if k.1+1<max g 1∧‖qG (x-zS)‖ < xc then xw (qG (x-zS))
 else 1
private lemma xl (g : ℕ) (k : Fin (max g 1)) : (∀ x a b,xK g k (x+qa a b)=xK g k x) ∧
 (∀ x,qP g k (qd x)→0<xK g k x∧ContDiffAt ℝ ∞ (xK g k) x) ∧
 (∀ x:E2,|x 0-(round (x 0):ℤ)| ≤ 3/8 → xK g k x=1):=by
 obtain⟨f,s,_⟩:=jU;have p:(0:ℝ)<zE:=by unfold zE;norm_num
 have y:(3/2)*qk<xc:=by unfold qk xc;norm_num
 have M:(xc:ℝ)<1/2:=by unfold xc;norm_num
 have m:∀(c x:E2),zE<qA c (qd x) →
  ContDiffAt ℝ ∞ (fun z=>if ‖qG (z-c)‖ < xc then xw (qG (z-c)) else 1) x:=by
  intro c x l
  by_cases hlt:‖qG (x-c)‖ < xc
  · obtain⟨a,b,F⟩:=jk (x-c);have B:x-c-qa a b=qG (x-c):=by rw[←F];abel
    have P:Continuous (fun z:E2=>‖z-c-qa a b‖) :=
     continuous_norm.comp ((ci0.sub cc0).sub cc0)
    refine(((f (x-c-qa a b) (by
     rw[B];exact(norm_ne_zero_iff.mp (lt_trans p l).ne'))).1).comp x
     ((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards[(isOpen_lt P cc0).mem_nhds (B.symm▸hlt)] with z n
    have E:qG (z-c)=z-c-qa a b :=(cAg qG (show z-c=(z-c-qa a b)+qa a b by abel)).trans
      ((v6 _ a b).trans (v5 ((qg _ 0).trans_lt (n.trans M)) ((qg _ 1).trans_lt (n.trans M))))
    change (if ‖qG (z-c)‖ < xc then xw (qG (z-c)) else 1) =xw (z-c-qa a b);rw[E,if_pos n]
  · refine(contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards[(isOpen_lt cc0 ((xo c).comp cqm)).mem_nhds (lLe y (le_of_not_gt hlt))] with z N
    split_ifs;· exact s _ (le_of_lt N)
    · rfl
 refine⟨fun x a b=>by
  unfold xK
  rw[show x+qa a b-zU=(x-zU)+qa a b by abel,
   show x+qa a b-zS=(x-zS)+qa a b by abel,
   v6,v6],
  fun x l=>⟨by
   unfold xK;split_ifs with h1 h2
   · exact(f _ (norm_ne_zero_iff.mp (lt_trans p (l.1 h1.1)).ne')).2
   · exact(f _ (norm_ne_zero_iff.mp (lt_trans p (l.2 h2.1)).ne')).2
   · exact z1p,by
   have heq:xK g k=fun z =>(if 0<k.1 then (if ‖qG (z-zU)‖ < xc then xw (qG (z-zU)) else 1) else 1) *
    (if k.1+1<max g 1 then (if ‖qG (z-zS)‖ < xc then xw (qG (z-zS)) else 1) else 1) :=
    funext fun z=>by
     have O:1/2≤‖qG (z-zU)‖ + ‖qG (z-zS)‖:=q0 (qd z)
     unfold xK;by_cases r:0<k.1<;>by_cases q:k.1+1<max g 1 <;>
      by_cases dL:‖qG (z-zU)‖ < xc<;>by_cases dR:‖qG (z-zS)‖ < xc <;>
      simp[r,q,dL,dR]
     unfold xc at dL dR;linarith only[O,dL,dR]
   rw[heq];refine ContDiffAt.mul ?_ ?_
   · by_cases r:0<k.1;· simpa[r] using m zU x (l.1 r)
     · simp only[r];exact contDiffAt_const
   · by_cases q:k.1+1<max g 1;· simpa[q] using m zS x (l.2 q)
     · simp only[q,ite_false];exact contDiffAt_const⟩,
  fun x G=>by
   have r:xc≤‖qG (x-zU)‖ :=le_trans (by unfold xc;norm_num) (vF G rfl)
   have q:xc≤‖qG (x-zS)‖ :=le_trans (by unfold xc;norm_num) (vF G rfl)
   unfold xK;rw[if_neg fun h=>not_lt_of_ge r h.2,if_neg fun h=>not_lt_of_ge q h.2]⟩
private lemma wR (g : ℕ) {c a : Fin (max g 1)} (hi : c.1 + 1 = a.1)
 {w : E2} (m : zE < ‖w‖) (b : ‖w‖ < xc) :
 xK g a (zU+zl w)*(qk^2/‖w‖ ^ 2)^2=xK g c (zS+w):=by
 have n:(xc:ℝ)<1/2:=by unfold xc;norm_num
 have p:(0:ℝ)<zE:=by unfold zE;norm_num
 have k:=qQ m b;have f:qG ((zS+w)-zS)=w:=by
  rw[add_sub_cancel_left,v5 ((qg w 0).trans_lt (b.trans n)) ((qg w 1).trans_lt (b.trans n))]
 have l:qG ((zU+zl w)-zU)=zl w:=by
  rw[add_sub_cancel_left,v5 ((qg _ 0).trans_lt (k.2.trans n)) ((qg _ 1).trans_lt (k.2.trans n))]
 have q:¬ ‖qG ((zS+w)-zU)‖ < xc:=by
  have r:1/2≤‖qG ((zS+w)-zU)‖ + ‖qG ((zS+w)-zS)‖ :=q0 (qd (zS+w))
  rw[f] at r;unfold xc at b ⊢;linarith only[r,b]
 have x:xK g a (zU+zl w)=xw (zl w):=by unfold xK;rw[l,if_pos ⟨by omega,k.2⟩]
 have s:xK g c (zS+w)=xw w:=by unfold xK;rw[if_neg fun h=>q h.2,f,if_pos ⟨by have:=a.2;omega,b⟩]
 rw[x,s];exact jU.2.2 w (norm_ne_zero_iff.mp (lt_trans p m).ne')
private lemma vO (g : ℕ) {W_ : E2 → ℝ} (af : ∀ x a b, W_ (x + qa a b) = W_ x)
 (am : ∀ x : E2, 1 / 4 ≤ |x 0 - (round (x 0) : ℤ)| → W_ x = 1)
 {f h : Fin (max g 1)} {s B : E2} {F M : ℝ}
 {h1 : F ≤ 1 / 4} {q : ∀ y ∈ ball s F, qP g f (qd y)}
 {h2 : M ≤ 1 / 4} {p : ∀ y ∈ ball B M, qP g h (qd y)}
 {n : E2} (V : n ∈ ball s F)
 (X : (qq g f s F h1 q).symm n ∈ (qq g h B M h2 p).source)
 (u v : E2) :
 let l:=qq g f s F h1 q;let k:=qq g h B M h2 p;let y2:=k (l.symm n);let L:=fderiv ℝ (k∘l.symm) n
 xK g h y2*((if h.1=0 then W_ y2 else 1)*((L u) 0*(L v) 0)+(L u) 1*(L v) 1) =
  xK g f n*((if f.1=0 then W_ n else 1)*(u 0*v 0)+u 1*v 1) ∧
 xK g h y2*((L u) 0*(L v) 1-(L u) 1*(L v) 0) =
  xK g f n*(u 0*v 1-u 1*v 0):=by
 set l:=qq g f s F h1 q;set k:=qq g h B M h2 p;have N:(0:ℝ)<zE:=by unfold zE;norm_num
 have r:∀(c w:E2) (a b:ℤ),c 0=1/2→‖w‖ < xc →W_ (c+w+qa a b)=1:=fun c w a b hc hw=>by
  rw[af];refine am _ ?_;have ai : |w 0| < 1/16:=(qg w 0).trans_lt (by unfold xc at hw;exact hw)
  rw[show(c+w) 0=1/2+w 0 by simp[hc]]
  have hm:=zC (round (1/2+w 0));have ht:=abs_add_le (1/2+w 0-(round (1/2+w 0):ℤ)) (-w 0)
  rw[abs_neg,show 1/2+w 0-(round (1/2+w 0):ℤ) + -w 0 =1/2-(round (1/2+w 0):ℤ) by ring] at ht
  have ah : |w 0| < 1/16:=ai;linarith only[hm,ht,ah]
 rcases vX V X with ⟨rfl,a,b,O⟩ | ⟨_,m,E,a1,b1,a2,b2,hw1,hw2,hcases,O⟩
 · have P:k (l.symm n)=n+qa a b:=O.eq_of_nhds;have ak:fderiv ℝ (k∘l.symm) n=cId ℝ E2 :=
    (((hasFDerivAt_id n).add_const (qa a b)).congr_of_eventuallyEq O).fderiv
   dsimp only;rw[P,ak,(xl g f).1,af];simp
 · set w:=n-m+qa a1 b1;have P:k (l.symm n)=E+zl w+qa a2 b2:=O.eq_of_nhds
   have ad:n=m+w+qa (-a1) (-b1) :=qf (by simp[w,qa];ring) (by simp[w,qa];ring)
   have Y:HasFDerivAt (fun z:E2=>z-m+qa a1 b1) (cId ℝ E2) n :=
    ((hasFDerivAt_id n).sub_const m).add_const (qa a1 b1)
   have G:HasFDerivAt (fun z:E2=>zl (z-m+qa a1 b1)) (ko w) n :=(HasFDerivAt.comp (g:=zl) n
     (zY (norm_ne_zero_iff.mp (lt_trans N hw1).ne')).1 Y).congr_fderiv
     (ContinuousLinearMap.comp_id _)
   have S:fderiv ℝ (k∘l.symm) n=ko w :=
    (((G.const_add E).add_const (qa a2 b2)).congr_of_eventuallyEq O).fderiv
   obtain⟨ab,aa⟩:=wa (norm_ne_zero_iff.mp (lt_trans N hw1).ne') u v
   have Q:xK g h (k (l.symm n))*(qk^2/‖w‖ ^ 2)^2=xK g f n:=by
    rw[P,(xl g h).1,ad,(xl g f).1]
    rcases hcases with ⟨hi,rfl,rfl⟩ | ⟨hi,rfl,rfl⟩
    · exact wR g hi hw1 hw2
    · have ae:=qQ hw1 hw2;have hg:=wR g hi ae.1 ae.2
      rw[x6 (norm_ne_zero_iff.mp (lt_trans N hw1).ne'),kw (norm_ne_zero_iff.mp (lt_trans N
       hw1).ne')] at hg
      have ag:‖w‖≠0:=(lt_trans N hw1).ne';have aj:(qk:ℝ)≠0:=by unfold qk;norm_num
      rw[←hg];field_simp[ag,aj]
   have U:m 0=1/2∧E 0=1/2:=by rcases hcases with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩<;>exact⟨rfl,rfl⟩
   have al:(if h.1=0 then W_ (k (l.symm n)) else 1)=1:=by
    split_ifs;· rw[P];exact r E (zl w) a2 b2 U.2 (qQ hw1 hw2).2
    · rfl
   have ac:(if f.1=0 then W_ n else 1)=1:=by
    split_ifs;· rw[ad];exact r m w (-a1) (-b1) U.1 hw2
    · rfl
   exact⟨by
    dsimp only;rw[al,ac,one_mul,one_mul,S,ab,←mul_assoc,Q],
    by dsimp only;rw[S,aa,←mul_assoc,Q]⟩
private lemma zD {g : ℕ} {a b : OPH (qy g) E2} (f : a ∈ atlas E2 (qy g)) (l : b ∈ atlas E2 (qy g))
 {p : qy g} (c : p ∈ a.source) (k : p ∈ b.source) (v : TSp I2 p) :
 mfderiv I2 I2 b p v=fderiv ℝ (b∘a.symm) (a p) (mfderiv I2 I2 a p v):=by
 have h:MDifferentiableAt I2 I2 a.symm (a p) :=(cSM (sMA f) (a.map_source c)).mdifferentiableAt qe
 have z:MDifferentiableAt I2 I2 a p :=(cMx (sMA f) c).mdifferentiableAt qe
 have y:MDifferentiableAt I2 I2 b (a.symm (a p)):=by
  rw[a.left_inv c];exact(cMx (sMA l) k).mdifferentiableAt qe
 have m:=mfderiv_comp (I:=I2) (I':=I2) (I'':=I2) (a p) y h
 have s:mfderiv I2 I2 a.symm (a p) (mfderiv I2 I2 a p v)=v:=by
  have h1:=(mfderiv_comp p h z).symm
  have h2:mfderiv I2 I2 (a.symm∘a) p=cId ℝ _ :=((hasMFDerivAt_id (I:=I2) p).congr_of_eventuallyEq
    (evM (a.open_source.mem_nhds c) fun q B=>a.left_inv B)).mfderiv
  exact cAg (fun T=>T v) (h1.trans h2)
 have r:mfderiv I2 I2 (b∘a.symm) (a p)=fderiv ℝ (b∘a.symm) (a p) :=mfderiv_eq_fderiv
 have n:mfderiv I2 I2 b (a.symm (a p)) (mfderiv I2 I2 a.symm (a p) (mfderiv I2 I2 a p v)) =
  fderiv ℝ (b∘a.symm) (a p) (mfderiv I2 I2 a p v) :=
  cAg (fun T=>T (mfderiv I2 I2 a p v)) (m.symm.trans r)
 rw[←n];have x:∀(q:qy g) (_:q=p) (w:E2),w=v →mfderiv I2 I2 b q w=mfderiv I2 I2 b p v:=by
  rintro _ rfl _ rfl;rfl
 exact(x (a.symm (a p)) (a.left_inv c) _ s).symm
private lemma q9 {g : ℕ} {e : OPH (qy g) E2}
 (he : e ∈ atlas E2 (qy g)) {y : E2} (b : y ∈ e.target) (u : E2) :
 mfderiv I2 I2 e (e.symm y) (mfderiv I2 I2 e.symm y u)=u:=by
 have a:MDifferentiableAt I2 I2 e.symm y :=(cSM (sMA he) b).mdifferentiableAt qe
 have f:MDifferentiableAt I2 I2 e (e.symm y) :=(cMx (sMA he) (e.map_target b)).mdifferentiableAt qe
 have h2:mfderiv I2 I2 (e∘e.symm) y=cId ℝ E2 :=((hasMFDerivAt_id (I:=I2) y).congr_of_eventuallyEq
   (evM (e.open_target.mem_nhds b) fun z c=>e.right_inv c)).mfderiv
 exact cAg (fun T=>T u) ((mfderiv_comp y f a).symm.trans h2)
private def vu (a b : ℝ) : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ where
 toFun u :={
   toFun:=fun v=>a*(u 0*v 0)+b*(u 1*v 1)
   map_add':=fun _ _=>by simp;ring
   map_smul':=fun _ _=>by simp;ring }
 map_add' _ _:=by ext;simp;ring
 map_smul' _ _:=by ext;simp;ring
private def kF (c : ℝ) : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ where
 toFun u :={
   toFun:=fun v=>c*(u 0*v 1-u 1*v 0)
   map_add':=fun _ _=>by simp;ring
   map_smul':=fun _ _=>by simp;ring }
 map_add' _ _:=by ext;simp;ring
 map_smul' _ _:=by ext;simp;ring
private def jd (g : ℕ) : vb (qy g) where
 form p :=
  let L:=(mfderiv I2 I2 (chartAt E2 p) p).toLinearMap
  (kF (xK g (qY g p).1 (chartAt E2 p p))).compl₁₂ L L
 alt p v:=by
  let w:E2:=mfderiv I2 I2 (chartAt E2 p) p v;let n:=xK g (qY g p).1 (chartAt E2 p p)
  change kF n w w=0;simp only[kF,LinearMap.coe_mk,AddHom.coe_mk];ring
 nonvanishing p:=by
  let d:=qY g p;let e:=chartAt E2 p;have E:p∈e.source:=mCS E2 p;have he:e∈atlas E2 (qy g):=cMA E2 p
  refine⟨mfderiv I2 I2 e.symm (e p) (e2 1 0),mfderiv I2 I2 e.symm (e p) (e2 0 1),?_⟩
  change kF (xK g d.1 (e p)) (mfderiv I2 I2 e p _) (mfderiv I2 I2 e p _)≠0
  have m:∀ u:E2,mfderiv I2 I2 e p (mfderiv I2 I2 e.symm (e p) u)=u :=
   fun u=>by
    have h:=q9 he (e.map_source E) u;have r:e.symm (e p)=p:=e.left_inv E
    have s:∀(q:qy g),q=p →mfderiv I2 I2 e p (mfderiv I2 I2 e.symm (e p) u) =
     mfderiv I2 I2 e q (mfderiv I2 I2 e.symm (e p) u):=by
     rintro _ rfl;rfl
    exact(s _ r).trans h
  rw[m,m]
  simp only[kF,LinearMap.coe_mk,AddHom.coe_mk,cons_val_zero,cons_val_one,mul_one,mul_zero,sub_zero]
  exact((xl g d.1).2.1 (e p) (d.2.2.2.2.1 (e p) (qi▸e.map_source E))).1.ne'
 smooth e he:=by
  obtain⟨k,x,F,c,f,rfl⟩:=he;intro y G;set a:=qq g k x F c f
  have b:a∈atlas E2 (qy g):=⟨k,x,F,c,f,rfl⟩
  refine(((xl g k).2.1 y (f y (qi▸G))).2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards[a.open_target.mem_nhds G] with z l
  set p:=a.symm z
  have N:=(zD b (cMA E2 p) (a.map_target l)
   (mCS E2 p) (mfderiv I2 I2 a.symm z (eSg 0 1))).trans
   (by rw[q9 b l,a.right_inv l];rfl)
  have h1:=(zD b (cMA E2 p) (a.map_target l)
   (mCS E2 p) (mfderiv I2 I2 a.symm z (eSg 1 1))).trans
   (by rw[q9 b l,a.right_inv l];rfl)
  have M:=(vO g (W_:=fun _=>1) (fun _ _ _=>rfl) (fun _ _=>rfl) (qi▸l) (mCS E2 p)
   (eSg 0 1) (eSg 1 1)).2
  change kF (xK g (qY g p).1 (chartAt E2 p p))
   (mfderiv I2 I2 (chartAt E2 p) p _) (mfderiv I2 I2 (chartAt E2 p) p _)=_
  have B:(eSg 0 (1:ℝ):E2) 0*(eSg 1 (1:ℝ):E2) 1 - (eSg 0 (1:ℝ):E2) 1*(eSg 1 (1:ℝ):E2) 0=1:=by simp
  rw[B,mul_one] at M;rw[N,h1,←M];simp only[kF,LinearMap.coe_mk,AddHom.coe_mk];rfl
private def j4 (g : ℕ) (m : E2 → ℝ) (G : ContDiff ℝ ∞ m)
 (r : ∀ x, 0 < m x) (s : ∀ x a b, m (x + qa a b) = m x)
 (Y : ∀ x : E2, 1 / 4 ≤ |x 0 - (round (x 0) : ℤ)| → m x = 1) : qB (qy g) where
 inner p :=
  let d:=qY g p;let y:=chartAt E2 p p;let l:=xK g d.1 y
  let L:=(mfderiv I2 I2 (chartAt E2 p) p).toLinearMap
  (vu (l*if d.1.1=0 then m y else 1) l).compl₁₂ L L
 symm p u v:=by
  let a:E2:=mfderiv I2 I2 (chartAt E2 p) p u;let b:E2:=mfderiv I2 I2 (chartAt E2 p) p v
  let d:=qY g p;let y:=chartAt E2 p p;let l:=xK g d.1 y
  change (l*if d.1.1=0 then m y else 1)*(a 0*b 0)+l*(a 1*b 1) =
   (l*if d.1.1=0 then m y else 1)*(b 0*a 0)+l*(b 1*a 1);ring
 pos p u hu:=by
  let d:=qY g p;let e:=chartAt E2 p;let y:=e p;have O:p∈e.source:=mCS E2 p
  have he:e∈atlas E2 (qy g):=cMA E2 p
  have E:=((xl g d.1).2.1 y (d.2.2.2.2.1 y (qi▸e.map_source O))).1
  have P:0<(if d.1.1=0 then m y else 1):=by
   split_ifs
   · exact r y
   · exact z1p
  set v:E2:=mfderiv I2 I2 e p u
  have hv:v≠0:=fun h0=>hu (by
   have V:MDifferentiableAt I2 I2 e.symm y :=(cSM (sMA he) (e.map_source O)).mdifferentiableAt qe
   have hc:MDifferentiableAt I2 I2 e p :=(cMx (sMA he) O).mdifferentiableAt qe
   have h2:mfderiv I2 I2 (e.symm∘e) p=cId ℝ _ :=((hasMFDerivAt_id (I:=I2) p).congr_of_eventuallyEq
     (evM (e.open_source.mem_nhds O) fun q hq=>e.left_inv hq)).mfderiv
   have U:=cAg (fun T=>T u) ((mfderiv_comp p V hc).symm.trans h2)
   exact U.symm.trans ((cAg (mfderiv I2 I2 e.symm y) h0).trans (map_zero _)))
  change 0<xK g d.1 y*(if d.1.1=0 then m y else 1)*(v 0*v 0) +xK g d.1 y*(v 1*v 1)
  by_cases hv0:v 0=0
  · have S:v 1≠0:=fun h1=>hv (qf hv0 h1)
    exact add_pos_of_nonneg_of_pos (by simp[hv0]) (mul_pos E (mul_self_pos.mpr S))
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos E P) (mul_self_pos.mpr hv0))
     (mlN E.le (mul_self_nonneg _))
 smooth e he i j:=by
  obtain⟨k,x,δ,n,B,rfl⟩:=he;intro y hy;set f:=qq g k x δ n B
  have h:f∈atlas E2 (qy g):=⟨k,x,δ,n,B,rfl⟩;let N:E2:=eSg i 1;let M:E2:=eSg j 1
  have Q:ContDiffAt ℝ ∞ (fun z:E2=>if k.1=0 then m z else 1) y:=by
   by_cases hk:k.1=0;· simpa[hk] using G.contDiffAt
   · simp only[hk,ite_false];exact contDiffAt_const
  refine((((xl g k).2.1 y (B y (qi▸hy))).2.mul
   ((Q.mul (contDiffAt_const (c:=N 0*M 0))).add (contDiffAt_const (c:=N 1*M
    1)))).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards[f.open_target.mem_nhds hy] with z F
  set p:=f.symm z
  have hi:=(zD h (cMA E2 p) (f.map_target F)
   (mCS E2 p) (mfderiv I2 I2 f.symm z N)).trans
   (by rw[q9 h F,f.right_inv F];rfl)
  have hj:=(zD h (cMA E2 p) (f.map_target F)
   (mCS E2 p) (mfderiv I2 I2 f.symm z M)).trans
   (by rw[q9 h F,f.right_inv F];rfl)
  have ht:=(vO g s Y (qi▸F) (mCS E2 p) N M).1
  change vu _ _ (mfderiv I2 I2 (chartAt E2 p) p _) (mfderiv I2 I2 (chartAt E2 p) p _)=_
  rw[hi,hj,←ht];simp only[vu,LinearMap.coe_mk,AddHom.coe_mk]
  have X:chartAt E2 p=qq g (qY g p).1 (qY g p).2.1
   (qY g p).2.2.1 (qY g p).2.2.2.1 (qY g p).2.2.2.2.1:=rfl
  rw[X];ring
private lemma vf (g : ℕ) {l : E2 → ℝ} (n : ContDiff ℝ ∞ l)
 (h : ∀ x, 0 < l x) (f : ∀ x a b, l (x + qa a b) = l x)
 (q : ∀ x : E2, 1 / 4 ≤ |x 0 - (round (x 0) : ℤ)| → l x = 1)
 {k : Fin (max g 1)} {x : E2} {m : ℝ} {hδ1 : m ≤ 1 / 4}
 {hok : ∀ y ∈ ball x m, qP g k (qd y)}
 {y : E2} (s : y ∈ ball x m) (u v : E2) :
 let e:=qq g k x m hδ1 hok
 (j4 g l n h f q).inner (e.symm y) (mfderiv I2 I2 e.symm y u) (mfderiv I2 I2 e.symm y v) =
 xK g k y*((if k.1=0 then l y else 1)*(u 0*v 0)+u 1*v 1):=by
 set e:=qq g k x m hδ1 hok;set p:=e.symm y;have he:e∈atlas E2 (qy g):=⟨k,x,m,hδ1,hok,rfl⟩
 have c:y∈e.target:=qi.symm▸s
 have hu:=(zD he (cMA E2 p) (e.map_target c)
  (mCS E2 p) (mfderiv I2 I2 e.symm y u)).trans
  (by rw[q9 he c,e.right_inv c];rfl)
 have z:=(zD he (cMA E2 p) (e.map_target c)
  (mCS E2 p) (mfderiv I2 I2 e.symm y v)).trans
  (by rw[q9 he c,e.right_inv c];rfl)
 have B:=(vO g f q s (mCS E2 p) u v).1
 change vu _ _ (mfderiv I2 I2 (chartAt E2 p) p _) (mfderiv I2 I2 (chartAt E2 p) p _)=_
 rw[hu,z,←B];simp only[vu,LinearMap.coe_mk,AddHom.coe_mk]
 have r:chartAt E2 p=qq g (qY g p).1 (qY g p).2.1
  (qY g p).2.2.1 (qY g p).2.2.2.1 (qY g p).2.2.2.2.1:=rfl
 rw[r];ring
private def q1 (g : ℕ) : qB (qy g) := j4 g (fun _=>1) cd0 (fun _=>z1p)
  (fun _ _ _=>rfl) (fun _ _=>rfl)
private def zu (m : ℕ) (x y : ℝ) : ℝ :=
 let M:=m+8
 1+(M:ℝ)^3*qo M x*(1-qo (M^4) ((M:ℝ)*y))
private lemma qO (m : ℕ) :
 let M:=m+8
 ContDiff ℝ ∞ (fun z:E2=>zu m (z 0) (z 1)) ∧
 (∀ x y,1≤zu m x y) ∧
 (∀ x a b,zu m ((x+qa a b) 0) ((x+qa a b) 1)=zu m (x 0) (x 1)) ∧
 (∀ x y:ℝ,1/(M:ℝ)≤|x-(round x:ℤ)| → zu m x y=1) ∧
 (∀ x (k:ℤ),zu m x ((k:ℝ)/(M:ℝ))=1):=by
 set M:=m+8;have h:3≤M:=by omega
 have g:3≤M^4:=le_trans (by norm_num:3≤8^4) (pow_le_pow_left (by omega) 4);have f:0<M:=by omega
 have c:(0:ℝ)<M:=cast_pos.mpr f
 refine⟨cd0.add ((cd0.mul ((qK h).comp (qc 0))).mul
  (cd0.sub ((qK g).comp (cd0.mul (qc 1))))),
  fun x y=>le_add_of_nonneg_right (mlN (mlN (pow_nonneg c.le 3) (zJ M x).1)
   (sub_nonneg.mpr (zJ (M^4) _).2)),
  fun x a b=>by
   dsimp only[zu,PiLp.add_apply,qa,cons_val_zero,cons_val_one]
   have h1:qo M (x 0+(a:ℝ))=qo M (x 0):=by simpa using(q8 M).int_mul a (x 0)
   have h2:qo (M^4) ((M:ℝ)*(x 1+(b:ℝ))) =qo (M^4) ((M:ℝ)*x 1):=by
    rw[mul_add,show(M:ℝ)*(b:ℝ)=(((M:ℤ)*b:ℤ):ℝ) by push_cast;rfl]
    simpa using(q8 (M^4)).int_mul ((M:ℤ)*b) ((M:ℝ)*x 1)
   rw[h1,h2],
  fun x y l=>by unfold zu;dsimp only;rw[xO f l];ring,
  fun x k=>by unfold zu;dsimp only;rw[mul_div_cancel₀ _ c.ne',js];ring⟩
private def qI (g m : ℕ) : qB (qy g) :=
 let c:=qO m
 j4 g (fun z=>zu m (z 0) (z 1)^2) (c.1.pow 2)
  (fun z=>sq_pos_of_pos (lLe z1p (c.2.1 (z 0) (z 1))))
  (fun z a b=>cAg (fun r=>r^2) (c.2.2.1 z a b))
  (fun z h=>by
   have f:1/((m+8:ℕ):ℝ)≤1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4≤m+8 by omega))
   rw[c.2.2.2.1 (z 0) (z 1) (f.trans h),one_pow])
private def zp (t : ℝ) : ℝ := (∫ s in (0:ℝ)..t,qo 8 s)/∫ s in 0..1,qo 8 s
private lemma x8 : ContDiff ℝ ∞ zp∧zp 0=0∧(∀ t (a:ℤ),zp (t+(a:ℝ))=zp t+(a:ℝ)) ∧
  (∀ t∈Icc (1/8:ℝ) (7/8),zp t=zp (1/2)):=by
 have q:ContDiff ℝ ∞ (qo 8):=qK (by norm_num)
 have c:Continuous (qo 8):=q.continuous;set I:ℝ:=∫ s in 0..1,qo 8 s
 have r:0<I:=integral_pos z1p c.continuousOn
  (fun s _=>(zJ 8 s).1) ⟨0,⟨le_rfl,z01⟩,by
   simpa using(show(0:ℝ)<qo 8 ((0:ℤ):ℝ) by rw[js];norm_num)⟩
 let J:ℝ→ℝ:=fun t=>∫ s in (0:ℝ)..t,qo 8 s
 have m:∀ t,HasDerivAt J (qo 8 t) t :=fun t=>iHD (c.intervalIntegrable 0 t)
   (c.stronglyMeasurableAtFilter volume (𝓝 t)) c.continuousAt
 have l:∀ n:ℕ,ContDiff ℝ n J:=by
  intro n;induction n with
  | zero=>exact contDiff_zero.mpr (show Differentiable ℝ J from
     fun t=>(m t).differentiableAt).continuous
  | succ n _ =>
    rw[show((n+1:ℕ):WithTop ℕ∞)=(n:ℕ∞)+1 by norm_cast]
    refine(contDiff_succ_iff_deriv (n:=(n:ℕ∞))).mpr ⟨fun t=>(m t).differentiableAt,by simp,?_⟩
    rw[show deriv J=qo 8 from funext fun t=>(m t).deriv]
    exact q.of_le (WithTop.coe_le_coe.mpr le_top)
 have h1:∀ t,zp (t+1)=zp t+1:=fun t=>by
  unfold zp;rw[←iAj (c.intervalIntegrable 0 t) (c.intervalIntegrable t (t+1)),qL c (q8 8) t]
  change (J t+I)/I=J t/I+1;field_simp[r.ne']
 have p:∀ t (a:ℤ),zp (t+(a:ℝ))=zp t+(a:ℝ):=fun t a=>by
  induction a using induction_on with
  | zero=>simp
  | succ k x =>
    rw[Int.cast_add,Int.cast_one,←add_assoc,h1,x,add_assoc]
  | pred k x =>
    have:=h1 (t+(-(k:ℤ)-1:ℤ));push_cast at this x ⊢
    rw[show t+(-(k:ℝ)-1)+1=t + -(k:ℝ) by ring] at this;linarith
 have g:∀ s∈Icc (1/8:ℝ) (7/8),qo 8 s=0:=fun s f=>by
  refine xO (by norm_num) ?_
  by_cases h:s<1/2
  · rw[show round s=0 by
     rw[round_eq];exact fEI.mpr ⟨by
      norm_num;linarith[f.1],
      by norm_num;linarith⟩]
    simp only[Int.cast_zero,sub_zero,abs_of_nonneg (by linarith[f.1]:0≤s)];exact f.1
  · rw[show round s=1 by
     rw[round_eq];exact fEI.mpr ⟨by norm_num;linarith,by norm_num;linarith[f.2]⟩]
    simp only[Int.cast_one];rw[abs_of_nonpos (by linarith[f.2])];linarith[f.2]
 refine⟨(contDiff_infty.mpr l).div_const I,by unfold zp;simp,p,fun t B=>?_⟩
 unfold zp;congr 1
 have z:=iAj (μ:=volume) (c.intervalIntegrable 0 (1/2)) (c.intervalIntegrable (1/2) t)
 have y:(∫ s in (0:ℝ)..t,qo 8 s)-∫ s in (0:ℝ)..(1/2),qo 8 s =∫ s in (1/2:ℝ)..t,qo 8 s:=by linarith
 suffices (∫ s in (1/2:ℝ)..t,qo 8 s)=0 by linarith
 refine(iCg fun s f=>g s ?_).trans integral_zero
 rw[mem_uIcc] at f
 rcases f with ⟨a,b⟩ | ⟨a,b⟩<;>exact⟨by linarith[B.1],by linarith[B.2]⟩
private lemma ww {c w : E2} (g : c = zU ∨ c = zS) (f : ‖w‖ < xc) (b : Fin 2) :
 xV (zp ((c+w) b)-zp (1/2))=0:=by
 have a:(c+w) b∈Icc (1/8:ℝ) (7/8):=by
  fin_cases b
  · have ha:=abs_lt.mp ((qg w 0).trans_lt (show ‖w‖ < 1/16 from f))
    change (c+w) 0∈_;rcases g with rfl | rfl <;>
     simp only[PiLp.add_apply,zU,zS,cons_val_zero]<;>exact⟨by linarith,by linarith⟩
  · have ha:=abs_lt.mp ((qg w 1).trans_lt (show ‖w‖ < 1/16 from f))
    change (c+w) 1∈_;rcases g with rfl | rfl <;>
     simp only[PiLp.add_apply,zU,zS,cons_val_one,cons_val_zero]<;>exact⟨by linarith,by linarith⟩
 rw[x8.2.2.2 _ a,sub_self,map_zero]
private def vD (c : Fin 2) : C(qr, vE) where
 toFun:=qLf (fun x:E2=>xV (zp (x c)-zp (1/2))) fun x y f=>by
  obtain⟨a,b,g⟩:=f;have hε:x c=y c+((if c=0 then a else b:ℤ):ℝ):=by
   have:=cAg (· c) g;fin_cases c<;>simp at this ⊢<;>linarith
  rw[hε,x8.2.2.1];exact zb.mpr ⟨if c=0 then a else b,by ring⟩
 continuous_toFun:=cql _ (v9.comp ((x8.1.continuous.comp (qN c)).sub cc0))
private def xn (g : ℕ) (k : Fin (max g 1)) (m : Fin 2) : C(qy g, vE) where
 toFun:=qLf (fun a:vS g=>if a.1.1=k then vD m a.1.2 else 0) fun a b n=>by
   have f:∀(c w:E2),(c=zU∨c=zS)→‖w‖ < xc →vD m (qd (c+w))=0:=fun c w q p=>ww q p m
   rcases n with rfl | ⟨_,w,l,h,ha,hb⟩ | ⟨_,w,l,h,ha,hb⟩
   · rfl
   · rw[ha,hb,f zS w (inr rfl) h,f zU (zl w) (inl rfl) (qQ l h).2]
     split_ifs<;>rfl
   · rw[ha,hb,f zS w (inr rfl) h,f zU (zl w) (inl rfl) (qQ l h).2]
     split_ifs<;>rfl
 continuous_toFun:=cql _ (continuous_iff_continuousAt.mpr fun a=>by
  have heq:(fun b:vS g=>if b.1.1=k then vD m b.1.2 else 0) =ᶠ[𝓝 a]
   fun b=>if a.1.1=k then vD m b.1.2 else 0:=by
   filter_upwards[((isOpen_discrete ({a.1.1}:Set _)).preimage
    (cf1.comp csv)).mem_nhds rfl] with b hb
   rw[show b.1.1=a.1.1 from hb]
  refine ContinuousAt.congr ?_ heq.symm
  by_cases hk:a.1.1=k
  · simp only[hk,ite_true];exact((vD m).continuous.comp (cf2.comp csv)).continuousAt
  · simp only[hk,ite_false];exact ca0)
private lemma wC (g : ℕ) (k : Fin (max g 1)) (h : Fin 2) (t : ℝ) :
 qP g k (qd (if h=0 then e2 t 0 else e2 0 t)):=by
 have b:∀ c:E2,(c=zU∨c=zS) →zE<qA c (qd (if h=0 then e2 t 0 else e2 0 t)):=fun c l=>by
  unfold qA zE;fin_cases h
  · refine lLe (by norm_num:(1/64:ℝ)<1/4) (le_trans ?_ (qg _ 1))
    rcases l with rfl | rfl
    · have f:round ((e2 t 0-zU) 1)=0:=by
       rw[round_eq];exact fEI.mpr ⟨by simp[zU];norm_num,by simp[zU];norm_num⟩
      change (1/4:ℝ)≤|(e2 t 0-zU) 1-(round ((e2 t 0-zU) 1):ℝ)|;rw[f];simp[zU]
    · have f:round ((e2 t 0-zS) 1)=-1:=by
       rw[round_eq];exact fEI.mpr ⟨by simp[zS];norm_num,by simp[zS];norm_num⟩
      change (1/4:ℝ)≤|(e2 t 0-zS) 1-(round ((e2 t 0-zS) 1):ℝ)|;rw[f];simp[zS];norm_num
  · refine lLe (by norm_num:(1/64:ℝ)<1/2) (le_trans ?_ (qg _ 0))
    have a:c 0=1/2:=by rcases l with rfl | rfl<;>rfl
    have f:round ((e2 0 t-c) 0)=0:=by rw[round_eq];exact fEI.mpr ⟨by simp[a],by simp[a]⟩
    change (1/2:ℝ)≤|(e2 0 t-c) 0-(round ((e2 0 t-c) 0):ℝ)|;rw[f,pSA,a];norm_num
 exact⟨fun _=>b zU (inl rfl),fun _=>b zS (inr rfl)⟩
private def xd (g : ℕ) (k : Fin (max g 1)) (b : Fin 2) : C(vE, qy g) where
 toFun z:=Quotient.liftOn' z (fun t =>
  vW ⟨(k,qd (if b=0 then e2 t 0 else e2 0 t)),wC g k b t⟩)
  fun s t a=>by
   rw[leftRel_apply,mem_zmultiples_iff] at a
   obtain⟨m,c⟩:=a;simp only[zsmul_eq_mul,mul_one] at c
   congr 1;apply sEx;refine pEx rfl (qh.mpr ?_)
   fin_cases b
   · exact⟨-m,0,qf (by simp[qa];linarith) (by simp[qa])⟩
   · exact⟨0,-m,qf (by simp[qa]) (by simp[qa];linarith)⟩
 continuous_toFun:=continuous_coinduced_dom.mpr (continuous_quot_mk.comp
  (cSMk (cc0.prodMk (continuous_quot_mk.comp (by
   fin_cases b
   · simpa using q3 ci0 cc0
   · simpa using q3 cc0 ci0))) _))
private lemma jb (g : ℕ) (k b : Fin (max g 1)) (f a : Fin 2) :
 jN ((xn g k f).comp (xd g b a))=if (k,f)=(b,a) then 1 else 0:=by
 suffices ((jN ((xn g k f).comp (xd g b a)):ℤ):ℝ) =
  ((if (k,f)=(b,a) then (1:ℤ) else 0):ℝ) by exact_mod_cast this
 rw[kx]
 by_cases hk:b=k
 · subst hk
   by_cases hε:a=f
   · subst hε;rw[if_pos rfl,Int.cast_one];have c:∀ t:ℝ,((xn g b a).comp (xd g b a)) (xV t) =
      xV (zp t-zp (1/2)):=fun t=>by
      change (if b=b then vD a _ else 0)=_;rw[if_pos rfl];fin_cases a<;>rfl
     refine(zZ (Γ:=fun t=>zp t-zp (1/2)) (x8.1.continuous.sub cc0).continuousOn
      fun t _=>(c t).symm).trans ?_
     have h1:=x8.2.2.1 0 1;simp only[zero_add,Int.cast_one] at h1;linarith[x8.2.1]
   · have l:(b,f)≠(b,a):=fun h=>hε (Prod.mk.inj h).2.symm;simp only[if_neg l]
     have c:∀ t:ℝ,((xn g b f).comp (xd g b a)) (xV t) =
      xV (zp 0-zp (1/2)):=fun t=>by
      change (if b=b then vD f _ else 0)=_;rw[if_pos rfl]
      fin_cases f<;>fin_cases a<;>first | exact False.elim (hε rfl) | rfl
     simpa[c] using xN (xV (zp 0-zp (1/2)))
 · have l:(k,f)≠(b,a):=fun h=>hk (Prod.mk.inj h).1.symm;simp only[if_neg l]
   have c:∀ t:ℝ,((xn g k f).comp (xd g b a)) (xV t)=0 :=fun _=>if_neg hk;simpa[c] using xN 0
private def kD (g : ℕ) : jg (qy g) →+ (Fin (max g 1) × Fin 2 → ℤ) :=
 QuotientAddGroup.lift (nHS (qy g))
  { toFun:=fun(f:C(qy g,vE)) (p:Fin (max g 1)×Fin 2)=>jN (f.comp (xd g p.1 p.2))
    map_zero':=funext fun _=>map_zero jN
    map_add':=fun k c=>funext fun p=>map_add jN (k.comp _) (c.comp _) }
  fun f ⟨F,hF⟩=>funext fun p=>by
   suffices (jN (f.comp (xd g p.1 p.2)):ℝ)=0 by exact_mod_cast this
   rw[kx];dsimp only[ContinuousMap.comp_apply]
   rw[zZ (Γ:=fun t=>F (xd g p.1 p.2 (xV t)))
    (F.continuous.comp ((xd g p.1 p.2).continuous.comp v9)).continuousOn
    fun t _=>hF _,show xV (1:ℝ)=xV 0 by simpa using wy 1,sub_self]
private lemma jT (g : ℕ) : Surjective (kD g) := fun n => by
 refine⟨∑ q:Fin (max g 1)×Fin 2,n q •(qMk (xn g q.1 q.2):jg (qy g)),funext fun p=>?_⟩
 rw[map_sum,Finset.sum_apply]
 have a:∀ q:Fin (max g 1)×Fin 2,kD g (n q•qMk (xn g q.1 q.2)) p =if q=p then n p else 0:=fun q=>by
  rw[map_zsmul,Pi.smul_apply,zsmul_eq_mul];change n q*jN ((xn g q.1 q.2).comp (xd g p.1 p.2))=_
  rw[jb];split_ifs with h
  · cases q;cases p;cases h;rw[mul_one]
  · rw[mul_zero]
 simp[a]
private def zQ (a : E2 → vE) (g f c b : ℝ) : ℝ :=
 zn (fun x=>a (e2 x c)) g f+zn (fun y=>a (e2 f y)) c b -
  zn (fun x=>a (e2 x b)) g f-zn (fun y=>a (e2 g y)) c b
private lemma vp {ψ : E2 → vE} {a1 a2 b1 b2 : ℝ}
 (a : ContinuousOn ψ ((fun p : ℝ × ℝ => e2 p.1 p.2) '' (uIcc a1 a2 ×ˢ uIcc b1 b2))) :
 zQ ψ a1 a2 b1 b2=0:=by
 let H:ℝ×ℝ→vE:=fun q=>ψ (e2 ((1-q.1)*a1+q.1*a2) ((1-q.2)*b1+q.2*b2))
 have b:ContinuousOn H (Icc 0 1×ˢIcc 0 1) :=a.comp (q3 (((cc0.sub cf1).mul cc0).add
    (cf1.mul cc0))
   (((cc0.sub cf2).mul cc0).add (cf2.mul cc0))).continuousOn
   fun q c=>⟨(_,_),⟨vc c.1,vc c.2⟩,rfl⟩
 have h:=xT b;simp only[H,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at h
 unfold zQ zn;linarith
private lemma j8 {c : E2 → vE} {a1 a2 f h g : ℝ} (b : a1 ≤ a2) (a : a2 ≤ f)
 (l : ContinuousOn (fun x => c (e2 x h)) (Icc a1 f))
 (k : ContinuousOn (fun x => c (e2 x g)) (Icc a1 f)) :
 zQ c a1 f h g=zQ c a1 a2 h g+zQ c a2 f h g:=by
 unfold zQ;rw[←xA b a l,←xA b a k];ring
private lemma kk {c : E2 → vE} {k h g b2 f : ℝ} (b : g ≤ b2) (a : b2 ≤ f)
 (m : ContinuousOn (fun y => c (e2 k y)) (Icc g f))
 (l : ContinuousOn (fun y => c (e2 h y)) (Icc g f)) :
 zQ c k h g f=zQ c k h g b2+zQ c k h b2 f:=by
 unfold zQ;rw[←xA b a m,←xA b a l];ring
private lemma ja (g : ℕ) (f : C(qy g, vE)) (k : Fin (max g 1)) :
 ∃ l:E2 → vE,ContinuousOn l {x | qP g k (qd x)} ∧(∀ x (c:qP g k (qd x)),l x=f (vW ⟨(k,qd x),c⟩)) ∧
  (∀ x a b,l (x+qa a b)=l x):=by
 classical
 let l:E2→vE:=fun x=>if c:qP g k (qd x) then f (vW ⟨(k,qd x),c⟩) else 0
 refine⟨l,?_,fun x c=>dif_pos c,fun x a b=>?_⟩
 · have O:IsOpen {x:E2 | qP g k (qd x)} :=(km g k).preimage cqm
   refine O.continuousOn_iff.mpr fun x c=>?_
   have p:ContinuousAt (fun z : {z:E2 | qP g k (qd z)} =>
    f (vW ⟨(k,qd z.1),z.2⟩)) ⟨x,c⟩ :=
    (f.continuous.comp (continuous_quot_mk.comp (cSMk
     (cc0.prodMk (continuous_quot_mk.comp csv)) _))).continuousAt
   rw[continuousAt_def] at p ⊢;intro V N;have m:l x=f (vW ⟨(k,qd x),c⟩):=dif_pos c;rw[m] at N
   obtain⟨P,F,E,y⟩:=_root_.mem_nhds_iff.mp (p V N);obtain⟨U,G,q⟩:=isOpen_induced_iff.mp E
   exact mem_of_superset ((O.inter G).mem_nhds ⟨c,by
    change (⟨x,c⟩ : {z | qP g k (qd z)})∈Subtype.val ⁻¹' U;exact q▸y⟩) fun z ⟨s,r⟩=>by
    have n:qP g k (qd z):=s;change (if c:qP g k (qd z) then f (vW ⟨(k,qd z),c⟩) else 0)∈V
    rw[dif_pos n];exact F (by change (⟨z,n⟩ : {w | qP g k (qd w)})∈P;rw[←q];exact r)
 · have M:qd (x+qa a b)=qd x:=qh.mpr ⟨a,b,by abel⟩
   by_cases c:qP g k (qd x)
   · have B:qP g k (qd (x+qa a b)):=M▸c
     dsimp only[l];rw[dif_pos B,dif_pos c];congr 2;exact sEx (pEx rfl M)
   · dsimp only[l];rw[dif_neg (fun h=>c (M▸h)),dif_neg c]
private lemma vH {s r : ℝ} (g : r < |s|) (h1 : r < 1 + s) (h2 : r < 1 - s) :
 r < |s-(round s:ℤ)|:=by
 have c:0≤r∨r<0:=le_or_gt 0 r
 rcases lt_or_ge |s| (1/2) with h | h
 · rwa[qs (k:=0) (by simpa using h),Int.cast_zero,sub_zero]
 · by_cases hs1 : |s| < 3/2
   · rcases le_or_gt 0 s with a | a
     · have b:round s=1:=by
        rw[round_eq];exact fEI.mpr
         ⟨by norm_num;linarith[abs_of_nonneg a],by norm_num;linarith[abs_of_nonneg a]⟩
       rw[b,Int.cast_one];exact h2.trans_le (by simpa using neg_le_abs (s-1))
     · rcases eq_or_lt_of_le (show s≤-(1/2) by linarith[abs_of_neg a]) with rfl | f
       · rw[show round (-(1/2):ℝ)=0 from by
          rw[round_eq];exact fEI.mpr ⟨by norm_num,by norm_num⟩];simpa using g
       · have b:round s=-1:=by
          rw[round_eq];exact fEI.mpr
           ⟨by norm_num;linarith[abs_of_neg a],by norm_num;linarith⟩
         rw[b,cast_neg,Int.cast_one,sub_neg_eq_add]
         exact h1.trans_le (by simpa[add_comm] using le_abs_self (1+s))
   · have:r<0:=by
      rcases le_or_gt 0 s with a | a
      · linarith[abs_of_nonneg a]
      · linarith[abs_of_neg a]
     exact this.trans_le (aNn _)
private lemma v2 (g : ℕ) (k : Fin (max g 1)) {x y : ℝ}
 (q : zE < |x - 1 / 2| ∨ zE < |y - 1 / 4|) (p : zE < |x - 1 / 2| ∨ zE < |y - 3 / 4|)
 (m : x ∈ Icc (0 : ℝ) 1) (l : y ∈ Icc (0 : ℝ) 1) : qP g k (qd (e2 x y)) := by
 have n:(zE:ℝ)=1/64:=rfl;have a:∀ c:E2,c 0=1/2→c 1∈Icc (1/4:ℝ) (3/4) →
  (zE < |x-c 0|∨zE < |y-c 1|)→zE<qA c (qd (e2 x y)) :=
  fun c f b h=>h.elim (fun r=>(vH (by simpa[f] using r) (by linarith[m.1])
    (by linarith[m.2])).trans_le (by change _≤‖qG _‖;simpa[qG,f] using qg (qG (e2 x y-c)) 0))
   (fun h1=>(vH h1 (by linarith[l.1,b.2])
    (by linarith[l.2,b.1])).trans_le (by change _≤‖qG _‖;simpa[qG] using qg (qG (e2 x y-c)) 1))
 exact⟨fun _=>a zU rfl ⟨le_rfl,by norm_num[zU]⟩ q,fun _=>a zS rfl ⟨by norm_num[zS],le_rfl⟩ p⟩
private lemma yn (g : ℕ) (k : Fin (max g 1)) (c : E2 → vE)
 (B : ContinuousOn c {x | qP g k (qd x)}) (m : ∀ x a b, c (x + qa a b) = c x) :
 zQ c (1/2-qk) (1/2+qk) (1/4-qk) (1/4+qk) +
 zQ c (1/2-qk) (1/2+qk) (3/4-qk) (3/4+qk)=0:=by
 have S:(qk:ℝ)=1/32:=rfl;have F:(zE:ℝ)=1/64:=rfl;have O:∀{a1 a2 l b2},a1≤a2→l≤b2 →
  (∀ x∈Icc a1 a2,∀ y∈Icc l b2,qP g k (qd (e2 x y)))→zQ c a1 a2 l b2=0 :=
  fun ha hb U=>vp (B.mono fun _ ⟨p,V,he⟩=>by
   rw[uIcc_of_le ha,uIcc_of_le hb] at V;exact he▸U p.1 V.1 p.2 V.2)
 have z:∀ e:ℝ,(e=0∨e=1)→∀ a b,0≤a→b≤1 →
  ContinuousOn (fun y=>c (e2 e y)) (Icc a b):=fun e he a b ha hb =>
  B.comp (q3 cc0 ci0).continuousOn fun y q=>by
   have Y:zE < |e-1/2|:=by rcases he with rfl | rfl<;>norm_num [F]
   exact v2 g k (inl Y) (inl Y) (by rcases he with rfl | rfl<;>norm_num) ⟨ha.trans q.1,q.2.trans hb⟩
 have M:zQ c 0 1 0 1=0:=by
  have eH:zn (fun x=>c (e2 x 1)) 0 1=zn (fun x=>c (e2 x 0)) 0 1 :=
   cAg qx (funext fun _=>(cAg c (qf (by simp[qa]) (by simp[qa]))).trans (m _ 0 1))
  have eV:zn (fun y=>c (e2 1 y)) 0 1=zn (fun y=>c (e2 0 y)) 0 1 :=
   cAg qx (funext fun _=>(cAg c (qf (by simp[qa]) (by simp[qa]))).trans (m _ 1 0))
  unfold zQ;linarith
 have E:∀ l b2,0≤l→l≤b2→b2≤1 →(∀ y∈Icc l b2,zE < |y-1/4|∧zE < |y-3/4|)→zQ c 0 1 l b2=0 :=
  fun l b2 X G h1 q=>O z01 G fun x r y h =>
   v2 g k (inr (q y h).1) (inr (q y h).2) r ⟨X.trans h.1,h.2.trans h1⟩
 have n:∀ f:ℝ,(f=1/4∨f=3/4) →zQ c 0 1 (f-qk) (f+qk)=zQ c (1/2-qk) (1/2+qk) (f-qk) (f+qk) :=
  fun f N=>by
   have cH:∀ s:ℝ,(s=f-qk∨s=f+qk)→ContinuousOn (fun x=>c (e2 x s)) (Icc 0 1) :=
    fun s hs=>B.comp (q3 ci0 cc0).continuousOn fun x r=>by
     rcases N with rfl | rfl<;>rcases hs with rfl | rfl <;>
      exact v2 g k (inr (by norm_num [S,F])) (inr (by norm_num [S,F])) r
       ⟨by norm_num [S],by norm_num [S]⟩
   have c1:=cH _ (inl rfl);have c2:=cH _ (inr rfl)
   have P:∀ a1 a2,0≤a1→a1≤a2→a2≤1→(∀ x∈Icc a1 a2,zE < |x-1/2|) →
    zQ c a1 a2 (f-qk) (f+qk)=0:=fun a1 a2 X G h1 Q =>
    O G (by linarith) fun x r y q=>v2 g k (inl (Q x r)) (inl (Q x r)) ⟨X.trans r.1,r.2.trans h1⟩
     (by rcases N with rfl | rfl<;>exact⟨by linarith[q.1],by linarith[q.2]⟩)
   rw[j8 (a2:=1/2-qk) (by linarith) (by linarith) c1 c2,
    j8 (a1:=1/2-qk) (a2:=1/2+qk) (by linarith) (by linarith)
     (c1.mono (Icc_subset_Icc_left (by linarith))) (c2.mono (Icc_subset_Icc_left (by linarith))),
    P 0 _ le_rfl (by linarith) (by linarith) (fun _ h=>lt_abs.mpr (inr (by linarith[h.2]))),
    P _ 1 (by linarith) (by linarith) le_rfl (fun _ h=>lt_abs.mpr (inl (by linarith[h.1])))];ring
 rw[kk (b2:=1/4-qk) (by linarith) (by linarith) (z 0 (inl rfl) _ _ le_rfl le_rfl)
  (z 1 (inr rfl) _ _ le_rfl le_rfl),
  kk (b2:=1/4+qk) (by linarith) (by linarith) (z 0 (inl rfl) _ _ (by linarith) le_rfl)
   (z 1 (inr rfl) _ _ (by linarith) le_rfl),
  kk (b2:=3/4-qk) (by linarith) (by linarith) (z 0 (inl rfl) _ _ (by linarith) le_rfl)
   (z 1 (inr rfl) _ _ (by linarith) le_rfl),
  kk (b2:=3/4+qk) (by linarith) (by linarith) (z 0 (inl rfl) _ _ (by linarith) le_rfl)
   (z 1 (inr rfl) _ _ (by linarith) le_rfl),
  E 0 (1/4-qk) le_rfl (by linarith) (by linarith) (fun _ h =>
   ⟨lt_abs.mpr (inr (by linarith[h.2])),lt_abs.mpr (inr (by linarith[h.2]))⟩),
  E (1/4+qk) (3/4-qk) (by linarith) (by linarith) (by linarith) (fun _ h =>
   ⟨lt_abs.mpr (inl (by linarith[h.1])),lt_abs.mpr (inr (by linarith[h.2]))⟩),
  E (3/4+qk) 1 (by linarith) (by linarith) le_rfl (fun _ h =>
   ⟨lt_abs.mpr (inl (by linarith[h.1])),lt_abs.mpr (inl (by linarith[h.1]))⟩),
  n _ (inl rfl),n _ (inr rfl)] at M
 linarith
private lemma yh (g : ℕ) (f : C(qy g, vE)) (B p : Fin (max g 1)) (am : B.1 + 1 = p.1)
 (E m : E2 → vE) (aa : ContinuousOn E {x | qP g B (qd x)})
 (P : ContinuousOn m {x | qP g p (qd x)})
 (V : ∀ x (hx : qP g B (qd x)), E x = f (vW ⟨(B, qd x), hx⟩))
 (U : ∀ x (hx : qP g p (qd x)), m x = f (vW ⟨(p, qd x), hx⟩)) :
 zQ E (1/2-qk) (1/2+qk) (3/4-qk) (3/4+qk) = -zQ m (1/2-qk) (1/2+qk) (1/4-qk) (1/4+qk):=by
 set r:ℝ:=qk;have hr:r=1/32:=rfl;have ad:(zE:ℝ)=1/64:=rfl;have ah:(xc:ℝ)=1/16:=rfl
 have M:∀ w:E2,max (|w 0|) (|w 1|)=r → r ≤ ‖w‖ ∧ ‖w‖ < 3/2*r:=fun w hw=>by
  have h0:w 0^2≤r^2:=by rw[←sq_abs];nlinarith[le_max_left |w 0| |w 1|,aNn (w 0)]
  have h1:w 1^2≤r^2:=by rw[←sq_abs];nlinarith[le_max_right |w 0| |w 1|,aNn (w 1)]
  have hge:r^2≤‖w‖ ^ 2:=by
   rw[qJ];rcases max_choice |w 0| |w 1| with h | h <;>
    nlinarith[sq_abs (w 0),sq_abs (w 1),sqN (w 0),sqN (w 1),hw.symm.trans h]
  have hlt:‖w‖ ^ 2<(3/2*r)^2:=by rw[qJ];nlinarith
  exact⟨by nlinarith[nNg w],by nlinarith[nNg w]⟩
 let n:ℝ→E2→E2:=fun s w=>((1-s)*(r^2/‖w‖ ^ 2)+s)•e2 (w 0) (-w 1)
 have ab:∀ s∈Icc (0:ℝ) 1,∀ w:E2,r≤‖w‖∧‖w‖ < 3/2*r →
  zE<‖n s w‖∧‖n s w‖ < xc:=fun s G w ⟨h1,h2⟩=>by
  have Y:0<‖w‖:=by linarith
  have aj:0≤(1-s)*(r^2/‖w‖ ^ 2)+s :=add_nonneg (mlN (by linarith[G.2]) (by positivity)) G.1
  have hn:‖n s w‖=(1-s)*(r^2/‖w‖)+s*‖w‖:=by
   rw[norm_smul,norm_of_nonneg aj,show ‖e2 (w 0) (-w 1)‖=‖w‖ by
    rw[zF,zF];simp only[cons_val_zero,cons_val_one,neg_sq]];field_simp[Y.ne']
  have hq1:2/3*r < r^2/‖w‖:=(lt_div_iff₀ Y).mpr (by nlinarith)
  have hq2:r^2/‖w‖≤r:=(div_le_iff₀ Y).mpr (by nlinarith)
  rw[hn,ad,ah];exact⟨by nlinarith[G.1,G.2],by nlinarith[G.1,G.2]⟩
 have S:∀{u:E2},zE<‖u‖→‖u‖ < xc→qP g B (qd (zS+u)):=fun {u} h1 h2=>by
  have hR:=qE zS (h2.trans (by linarith))
  exact⟨fun _=>by linarith[q0 (qd (zS+u))],fun _=>hR▸h1⟩
 have Q:∀{u:E2},zE<‖u‖→‖u‖ < xc→qP g p (qd (zU+u)):=fun {u} h1 h2=>by
  have hL:=qE zU (h2.trans (by linarith))
  exact⟨fun _=>hL▸h1,fun _=>by linarith[q0 (qd (zU+u))]⟩
 have z:∀ γ:ℝ→E2,Continuous γ→(∀ t∈Icc (0:ℝ) 1,max |(γ t) 0| |(γ t) 1|=r) →
  qx (fun t=>E (zS+γ t))=qx (fun t=>m (zU+e2 ((γ t) 0) (-(γ t) 1))) +
   qx (fun s=>m (zU+n s (γ 0)))-qx (fun s=>m (zU+n s (γ 1))) :=
  fun γ X hb=>by
   have al:ContinuousOn (fun q:ℝ×ℝ=>m (zU+n q.1 (γ q.2))) (Icc 0 1×ˢIcc 0 1) :=
    P.comp (continuousOn_const.add ((((cc0.sub cf1).continuousOn.mul
     (continuousOn_const.div ((continuous_norm.comp (X.comp cf2)).pow 2).continuousOn
      fun q hq=>pow_ne_zero 2 (show ‖γ q.2‖≠0 by linarith[(M _ (hb q.2 hq.2)).1]))).add
     cf1.continuousOn).smul
     ((q3 (qN 0) (qN 1).neg).comp (X.comp cf2)).continuousOn))
     fun q hq=>let ⟨a,b⟩:=ab q.1 hq.1 _ (M _ (hb q.2 hq.2));Q a b
   have ac:=xT al;have F:∀ t∈Icc (0:ℝ) 1,zE<‖γ t‖∧‖γ t‖ < xc:=fun t l =>
    ⟨by linarith[(M _ (hb t l)).1],by linarith[(M _ (hb t l)).2]⟩
   have h0:qx (fun t=>E (zS+γ t))=qx (fun t=>m (zU+n 0 (γ t))) :=
    vl (aa.comp (cc0.add X).continuousOn fun t l =>
     S (F t l).1 (F t l).2) fun t l=>by
      have ai:n 0 (γ t)=zl (γ t):=by simp[n,zl,r]
      have af:=qQ (F t l).1 (F t l).2;rw[ai,V _ (S (F t l).1 (F t l).2),U _ (Q af.1 af.2)]
      exact cAg f (qSd (inr (inl ⟨am,γ t,(F t l).1,(F t l).2,rfl,rfl⟩)))
   have h1:(fun t=>m (zU+n 1 (γ t)))=fun t=>m (zU+e2 ((γ t) 0) (-(γ t) 1)):=by ext t;simp[n]
   rw[h1] at ac;linarith
 let k:ℝ→ℝ:=fun t=>(1-t)*(-r)+t*r;have hl:Continuous k:=by fun_prop
 have ae:∀ t∈Icc (0:ℝ) 1,|k t|≤r:=fun t l =>
  abs_le.mpr ⟨by dsimp[k];nlinarith[l.1,l.2],by dsimp[k];nlinarith[l.1,l.2]⟩
 have O:∀ s:ℝ,|s|=r→∀ t∈Icc (0:ℝ) 1,max |k t| |s|=r∧max |s| |k t|=r :=
  fun s G t l=>⟨G▸max_eq_right (G.symm▸ae t l),G▸max_eq_left (G.symm▸ae t l)⟩
 have N : |r|=r∧|-r|=r:=⟨abs_of_pos (by linarith),by rw[abs_neg,abs_of_pos (by linarith)]⟩
 have sB:=z (fun t=>e2 (k t) (-r)) (q3 hl cc0) fun t l=>(O _ N.2 t l).1
 have sT:=z (fun t=>e2 (k t) r) (q3 hl cc0) fun t l=>(O _ N.1 t l).1
 have sR:=z (fun t=>e2 r (k t)) (q3 cc0 hl) fun t l=>(O _ N.1 t l).2
 have sL:=z (fun t=>e2 (-r) (k t)) (q3 cc0 hl) fun t l=>(O _ N.2 t l).2
 simp only[show k 0=-r by simp[k],show k 1=r by simp[k]] at sB sT sR sL
 have hH:∀(ψ:E2→vE) (c:E2) (s:ℝ),
  qx (fun t=>ψ (c+e2 (k t) s))=zn (fun x=>ψ (e2 x (c 1+s))) (c 0-r) (c 0+r) :=
  fun ψ c s=>cAg qx (funext fun t=>cAg ψ (qf (by simp[k];ring) (by simp)))
 have ak:∀ s:ℝ,qx (fun t=>E (zS+e2 s (k t))) =zn (fun y=>E (e2 (1/2+s) y)) (3/4-r) (3/4+r) :=
  fun s=>cAg qx (funext fun t=>cAg E (qf (by simp[zS]) (by simp[zS,k];ring)))
 have ag:∀ s:ℝ,|s|=r→qx (fun t=>m (zU+e2 s (-(k t)))) =
  -zn (fun y=>m (e2 (1/2+s) y)) (1/4-r) (1/4+r):=fun s G=>by
  rw[←w3 (α:=fun y=>m (e2 (1/2+s) y)) (P.comp (q3 cc0 ci0).continuousOn fun y hy=>by
   rw[uIcc_of_le (by linarith)] at hy
   have hx:zE < |(1/2+s)-1/2|:=by simpa[G,hr,ad] using(show(1/64:ℝ)<1/32 by norm_num)
   exact v2 g p (inl hx) (inl hx) ⟨by linarith[(abs_le.mp G.le).1],by linarith[(abs_le.mp G.le).2]⟩
    ⟨by linarith[hy.1],by linarith[hy.2]⟩)]
  exact cAg qx (funext fun t=>cAg m (qf (by simp[zU]) (by simp[zU,k];ring)))
 simp only[cons_val_zero,cons_val_one,neg_neg,hH,ak,ag r N.1,ag (-r) N.2,
  show zS 0=1/2 from rfl,show zS 1=3/4 from rfl,
  show zU 0=1/2 from rfl,show zU 1=1/4 from rfl,←sub_eq_add_neg] at sB sT sR sL
 unfold zQ;linarith
private lemma wY (g : ℕ) (f : C(qy g, vE)) :
 ∀ k:Fin (max g 1),∀ c:E2 → vE,ContinuousOn c {x | qP g k (qd x)} →
  (∀ x (S:qP g k (qd x)),c x=f (vW ⟨(k,qd x),S⟩)) →
  (∀ x a b,c (x+qa a b)=c x) →
  zQ c (1/2-qk) (1/2+qk) (1/4-qk) (1/4+qk)=0 ∧
  zQ c (1/2-qk) (1/2+qk) (3/4-qk) (3/4+qk)=0:=by
 have B:=yn g;have E:=yh g f
 suffices ∀ n (y:n<max g 1) (c:E2→vE),ContinuousOn c {x | qP g ⟨n,y⟩ (qd x)} →
  (∀ x (S:qP g ⟨n,y⟩ (qd x)),c x=f (vW ⟨(⟨n,y⟩,qd x),S⟩)) →
  (∀ x a b,c (x+qa a b)=c x) →
  zQ c (1/2-qk) (1/2+qk) (1/4-qk) (1/4+qk)=0 ∧
  zQ c (1/2-qk) (1/2+qk) (3/4-qk) (3/4+qk)=0 by
  intro k;exact this k.1 k.2
 intro n;induction n with
 | zero =>
   intro y c s _ r;have N:zQ c (1/2-qk) (1/2+qk) (1/4-qk) (1/4+qk)=0 :=
    vp (s.mono fun _ ⟨p,F,he⟩=>by
     have O:(qk:ℝ)=1/32:=rfl;rw[O,uIcc_of_le (by norm_num),uIcc_of_le (by norm_num)] at F
     rw[←he];refine⟨fun h=>(Nat.lt_irrefl 0 h).elim,fun _=>?_⟩
     refine lLe (by unfold zE;norm_num:(zE:ℝ)<1/4) (le_trans ?_ (qg _ 1))
     simp only[qG,pSA,zS,cons_val_one,cons_val_zero,cons_val_one]
     by_cases hq:p.2<1/4
     · rw[show round (p.2-3/4)=-1 by
        rw[round_eq];exact fEI.mpr ⟨by
         norm_num;linarith[F.2.1],
         by norm_num;linarith⟩];push_cast
       rw[abs_of_nonneg (by linarith[F.2.1])];linarith[F.2.1]
     · rw[show round (p.2-3/4)=0 by
        rw[round_eq];exact fEI.mpr ⟨by
         norm_num;linarith,
         by norm_num;linarith[F.2.2]⟩];push_cast
       rw[abs_of_neg (by linarith[F.2.2])];linarith[F.2.2])
   have M:=B ⟨0,y⟩ c s r;rw[N,zero_add] at M;exact⟨N,M⟩
 | succ m V =>
   intro y c s he r;have U:m<max g 1:=Nat.lt_of_succ_le y.le;obtain⟨G,z,q,l⟩:=ja g f ⟨m,U⟩
   have Q:=(V U G z q l).2;have P:=E ⟨m,U⟩ ⟨m+1,y⟩ rfl G c z s q he
   have N:zQ c (1/2-qk) (1/2+qk) (1/4-qk) (1/4+qk)=0 :=neg_eq_zero.mp (P.symm.trans Q)
   exact⟨N,by have M:=B ⟨m+1,y⟩ c s r;rw[N,zero_add] at M;exact M⟩
private lemma wq : IsPreconnected {w : E2 | zE < ‖w‖ ∧ ‖w‖ < xc} := by
 let P:ℝ×ℝ→E2:=fun p=>e2 (p.1*cos p.2) (p.1*sin p.2)
 have f:Continuous P:=q3 (cf1.mul (continuous_cos.comp cf2))
  (cf1.mul (continuous_sin.comp cf2))
 have heq : {w:E2 | zE<‖w‖∧‖w‖ < xc}=P '' (Ioo zE xc×ˢuniv):=ext fun w=>by
  refine⟨fun⟨h1,h2⟩=>?_,fun⟨⟨r,a⟩,⟨g,_⟩,hw⟩=>?_⟩
  · have b:0<‖w‖:=lt_trans (by unfold zE;norm_num) h1;have m:w 0/‖w‖∈Icc (-1:ℝ) 1:=by
     rw[mem_Icc,←abs_le,abs_div,abs_of_pos b,div_le_one b];exact qg w 0
    let a:=if 0≤w 1 then arccos (w 0/‖w‖) else -arccos (w 0/‖w‖)
    refine⟨(‖w‖,a),⟨⟨h1,h2⟩,trivial⟩,qf ?_ ?_⟩
    · dsimp[P,a];split_ifs<;>simp[cos_arccos m.1 m.2,mul_div_cancel₀ _ b.ne']
    · have k:√(1-(w 0/‖w‖)^2)=|w 1| / ‖w‖:=by
       rw[div_pow,one_sub_div (pow_ne_zero 2 b.ne'),show ‖w‖ ^ 2-w 0^2=w 1^2 by rw[qJ];ring,
        Real.sqrt_div' _ (sqN _),sqrt_sq_eq_abs,sqrt_sq b.le]
      dsimp[P,a];split_ifs with h
      · rw[sin_arccos,k,abs_of_nonneg h,mul_div_cancel₀ _ b.ne']
      · rw[sin_neg,sin_arccos,k,abs_of_neg (lt_of_not_ge h)];field_simp[b.ne']
  · have c:0 < r:=lt_trans (by unfold zE;norm_num) g.1;have l:‖w‖=r:=by
     rw[←hw,←sqrt_sq (nNg _),qJ];dsimp[P]
     rw[show(r*cos a)^2+(r*sin a)^2 =r^2*(cos a^2+sin a^2) by ring,
      cos_sq_add_sin_sq,mul_one,sqrt_sq c.le]
    exact⟨l▸g.1,l▸g.2⟩
 rw[heq];exact(isPreconnected_Ioo.prod isPreconnected_univ).image P f.continuousOn
private lemma w4 {α : ℝ → vE} {a b : ℝ} (g : ContinuousOn α (uIcc a b)) :
 xV (zn α a b)=α b-α a:=by
 have l:ContinuousOn (fun t=>α ((1-t)*a+t*b)) (Icc 0 1) :=
  g.comp (((cc0.sub ci0).mul cc0).add (ci0.mul cc0)).continuousOn fun t f =>
   mem_uIcc.mpr ((le_total a b).imp (fun h=>⟨by
     linarith[mlN f.1 (sub_nonneg.mpr h)],
     by linarith[mlN (sub_nonneg.mpr f.2) (sub_nonneg.mpr h)]⟩)
    (fun h=>⟨by
     linarith[mlN (sub_nonneg.mpr f.2) (sub_nonneg.mpr h)],
     by linarith[mlN f.1 (sub_nonneg.mpr h)]⟩))
 obtain⟨Γ,_,c,hd⟩:=zw l;change xV (qx _)=_;rw[hd,map_sub]
 have k:=c 0 ⟨le_rfl,z01⟩;have h1:=c 1 ⟨z01,le_rfl⟩
 simp only[sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at k h1;rw[h1,k]
private lemma wG {α : ℝ → vE} (a b d : ℝ) :
 zn α (a+d) (b+d)=zn (fun x=>α (x+d)) a b :=
 cAg qx (funext fun _=>cAg α (by ring))
private lemma kp (g : ℕ) (k : Fin (max g 1)) (e : ℝ) {z : E2}
 (N : qP g k (qd z)) (m : z 0 ∈ Ioo (-1 / 8 : ℝ) (9 / 8))
 (b : (e = 0 ∧ z 0 ≤ 1 / 2) ∨ (e = 1 ∧ 1 / 2 ≤ z 0)) :
 ∀ x∈uIcc e (z 0),qP g k (qd (e2 x (z 1))):=fun x q=>by
 have a:∀ s∈Icc (-(1/2):ℝ) (1/2),|s-(round s:ℤ)| = |s| := fun s p=>by
  by_cases h1:s = -(1/2)
  · rw[h1,show round (-(1/2):ℝ)=0 from by
     rw[round_eq];exact fEI.mpr ⟨by norm_num,by norm_num⟩];norm_num
  · by_cases h2:s=1/2
    · rw[h2,show round (1/2:ℝ)=1 from by
       rw[round_eq];exact fEI.mpr ⟨by norm_num,by norm_num⟩];norm_num
    · rw[qs (k:=0) (by
       simp only[Int.cast_zero,sub_zero];exact abs_lt.mpr ⟨lLN p.1 (nSy h1),lLN p.2 h2⟩),
       Int.cast_zero,sub_zero]
 have n:∀ c:E2,c 0=1/2 → zE<qA c (qd z) →zE<qA c (qd (e2 x (z 1))):=fun c U r=>by
  have V : |(qG (z-c)) 0| ≤ |(qG (e2 x (z 1)-c)) 0| ∨(1/64:ℝ) < |(qG (e2 x (z 1)-c)) 0|:=by
   simp only[qG,pSA,cons_val_zero,U]
   rcases b with ⟨rfl,G⟩ | ⟨rfl,M⟩
   · rcases lt_trichotomy x 0 with B | rfl | B
     · have S : -1/8<x:=(mem_uIcc.mp q).elim (fun h=>by linarith) (fun h=>m.1.trans_le h.1)
       right;rw[show round (x-1/2)=-1 from by
        rw[round_eq];exact fEI.mpr ⟨by
         norm_num;linarith,
         by norm_num;linarith⟩];push_cast;rw[abs_of_pos (by linarith)];linarith
     · right;rw[a (0-1/2) ⟨by norm_num,by norm_num⟩];norm_num
     · have P:x≤z 0:=(mem_uIcc.mp q).elim And.right (fun h=>by linarith[h.2])
       left;rw[a (z 0-1/2) ⟨by linarith,by linarith⟩,a (x-1/2) ⟨by linarith,by linarith⟩,
        abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];linarith
   · rcases lt_trichotomy 1 x with y | E | y
     · have Q:x<9/8:=(mem_uIcc.mp q).elim (fun h=>h.2.trans_lt m.2) (fun h=>by linarith)
       right;rw[show round (x-1/2)=1 from by
        rw[round_eq];exact fEI.mpr ⟨by
         norm_num;linarith,
         by norm_num;linarith⟩];push_cast;rw[abs_of_neg (by linarith)];linarith
     · right;rw[←E,a (1-1/2) ⟨by norm_num,by norm_num⟩];norm_num
     · have O:z 0≤x:=(mem_uIcc.mp q).elim (fun h=>by linarith[h.1]) And.left
       left;rw[a (z 0-1/2) ⟨by linarith,by linarith⟩,a (x-1/2) ⟨by linarith,by linarith⟩,
        abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];linarith
  rcases V with f | l
  · refine lLe r ?_;change ‖qG (z-c)‖≤‖qG (e2 x (z 1)-c)‖
    rw[←sqrt_sq (nNg (qG (z-c))),←sqrt_sq (nNg (qG (e2 x (z 1)-c)))];refine srL ?_
    rw[qJ,qJ,show(qG (e2 x (z 1)-c)) 1=(qG (z-c)) 1 from by simp[qG]]
    have p:=mul_self_le_mul_self (aNn _) f;rw[←sq,←sq,sq_abs,sq_abs] at p;linarith only[p]
  · exact lLe l (qg _ 0)
 exact⟨fun F=>n zU rfl (N.1 F),fun F=>n zS rfl (N.2 F)⟩
private lemma k4 {z c : E2} (b : z 0 = c 0) :
 qA c (qd z)≤|z 1-c 1|:=by
 change ‖qG (z-c)‖≤|z 1-c 1|;have a:(qG (z-c)) 0=0:=by simp[qG,b]
 rw[←sqrt_sq (nNg _),qJ,a,zero_pow two_ne_zero,zero_add,sqrt_sq_eq_abs]
 simpa[qG] using vm (z 1-c 1) 0
private lemma wV0 {Ω : Set E2} (hsh : ∀ (x : E2) (a b : ℤ), x ∈ Ω → e2 (x 0 - a) (x 1 - b) ∈ Ω)
 {F0 : E2 → ℝ}
 (aH : ∀ z ∈ Ω, z 0 ∈ Ioo (-1 / 8 : ℝ) (9 / 8) → z 1 ∈ Ioo (-1 / 8 : ℝ) (9 / 8) → ContinuousAt F0 z)
 (bs : ∀ u v, u ∈ Ioo (-1 / 8 : ℝ) (1 / 8) → F0 (e2 (u + 1) v) = F0 (e2 u v))
 (br : ∀ u v, F0 (e2 u (v + 1)) = F0 (e2 u v)) :
 let F : E2 → ℝ := fun x => F0 (e2 (x 0 - floor (x 0)) (x 1 - floor (x 1)))
 (∀ x y : E2, xC (x - y) → F x = F y) ∧ ∀ x ∈ Ω, ContinuousAt F x := by
 let S:ℝ→ℝ:=fun s=>s-floor s;intro F;have ad:∀ s,S s∈Ico (0:ℝ) 1:=fun s =>
  ⟨sub_nonneg.mpr (floor_le s),sub_lt_iff_lt_add'.mpr (lt_floor_add_one s)⟩
 have ae:∀(g1:ℝ→ℝ),(∀ s∈Ioo (-1/8:ℝ) (1/8),g1 (s+1)=g1 s) →
  ∀(s:ℝ) (n:ℤ),s-n∈Ioo (-1/8:ℝ) (9/8)→g1 (S s)=g1 (s-n):=fun g1 hg s n hn=>by
  rcases lt_or_ge (s-n) 0 with h0 | h0
  · have hf:floor s=n-1:=fEI.mpr ⟨by push_cast;linarith[hn.1],by push_cast;linarith⟩
    rw[show S s=s-n+1 by dsimp only[S];rw[hf];push_cast;ring];exact hg _ ⟨hn.1,by linarith⟩
  · rcases lt_or_ge (s-n) 1 with h1 | h1
    · have hf:floor s=n:=fEI.mpr ⟨by linarith,by linarith⟩;dsimp only[S];rw[hf]
    · have hf:floor s=n+1:=fEI.mpr ⟨by push_cast;linarith,by push_cast;linarith[hn.2]⟩
      have hs:S s=s-n-1:=by dsimp only[S];rw[hf];push_cast;ring
      rw[show s-(n:ℝ)=S s+1 by linarith,hg _ ⟨by linarith,by linarith[hn.2]⟩]
 refine⟨fun x y ⟨a,b,h⟩=>?_,fun x hx=>?_⟩
 · have aU:∀ s (n:ℤ),S (s+n)=S s:=fun s n=>by dsimp only[S];rw[Int.floor_add_intCast];push_cast;ring
   have e0:x 0=y 0+a:=by have:=cAg (fun w:E2=>w 0) h;simp[qa] at this;linarith
   have e1:x 1=y 1+b:=by have:=cAg (fun w:E2=>w 1) h;simp[qa] at this;linarith
   change F0 (e2 (S (x 0)) (S (x 1)))=F0 (e2 (S (y 0)) (S (y 1)));rw[e0,e1,aU,aU]
 · set a:=floor (x 0);set b:=floor (x 1);let sh:E2→E2:=fun y=>e2 (y 0-a) (y 1-b)
   have ai:Continuous sh:=q3 ((qN 0).sub cc0) ((qN 1).sub cc0)
   have aI:∀ s,S s∈Ioo (-1/8:ℝ) (9/8):=fun s =>
    ⟨lt_of_lt_of_le (by norm_num) (ad s).1,(ad s).2.trans (by norm_num)⟩
   have aN:(sh x) 0∈Ioo (-1/8:ℝ) (9/8):=aI (x 0);have aM:(sh x) 1∈Ioo (-1/8:ℝ) (9/8):=aI (x 1)
   exact(cAt (g:=F0) (f:=sh) (aH _ (hsh x a b hx) aN aM) ai.continuousAt).congr (evM
    (((isOpen_Ioo.preimage ((qN 0).comp ai)).inter
     (isOpen_Ioo.preimage ((qN 1).comp ai))).mem_nhds ⟨aN,aM⟩)
    fun y ⟨an,be⟩=>((ae (fun u=>F0 (e2 u (S (y 1)))) (fun u hu=>bs u _ hu) _ a an).trans
     (ae (fun v=>F0 (e2 (y 0-a) v)) (fun v _=>br _ v) _ b be)).symm)
private lemma wV {g : ℕ} {f : C(qy g, vE)} (k : Fin (max g 1))
 (bo : jN (f.comp (xd g k 0)) = 0) (bn : jN (f.comp (xd g k 1)) = 0) :
 ∃ G : {p:qr | qP g k p}→ℝ,Continuous G ∧∀ p : {p:qr | qP g k p},xV (G p)=f (vW ⟨(k,p.1),p.2⟩):=by
 obtain⟨ψ,B,aa,ac⟩:=ja g f k;obtain⟨bh,bg⟩:=wY g f k ψ B aa ac
 have N:(qk:ℝ)=1/32:=rfl;have E:(zE:ℝ)=1/64:=rfl;let Ω:Set E2:={x | qP g k (qd x)}
 have U:IsOpen Ω:=(km g k).preimage cqm;have ao:∀ x y,ψ (e2 (x+1) y)=ψ (e2 x y):=fun x y =>
  (cAg ψ (qf (by simp[qa]) (by simp[qa]))).trans (ac (e2 x y) 1 0)
 have aP:∀ x y,ψ (e2 x (y+1))=ψ (e2 x y):=fun x y =>
  (cAg ψ (qf (by simp[qa]) (by simp[qa]))).trans (ac (e2 x y) 0 1)
 have ag:∀ e:ℝ,(e=0∨e=1)→∀ y,e2 e y∈Ω:=fun e he y=>by
  have hv:∀ c:E2,c 0=1/2→zE<qA c (qd (e2 e y)):=fun c hc =>
   (vH (s:=e-c 0) (by rcases he with rfl | rfl<;>norm_num[hc,E])
    (by rcases he with rfl | rfl<;>norm_num [hc,E])
    (by rcases he with rfl | rfl<;>norm_num [hc,E])).trans_le
    (by change _≤‖qG _‖;simpa[qG] using qg (qG (e2 e y-c)) 0)
  exact⟨fun _=>hv zU rfl,fun _=>hv zS rfl⟩
 have a8:zn (fun x=>ψ (e2 x 0)) 0 1=0:=(k1 _).trans
  ((vl (f.continuous.comp ((xd g k 0).continuous.comp cqm)).continuousOn
   fun t _=>(aa _ (by simpa using wC g k 0 t)).symm).symm.trans
   (by have h:=kx (f.comp (xd g k 0));rw[bo,Int.cast_zero] at h;exact h.symm))
 have a7:zn (fun y=>ψ (e2 0 y)) 0 1=0:=(k1 _).trans
  ((vl (f.continuous.comp ((xd g k 1).continuous.comp cqm)).continuousOn
   fun t _=>(aa _ (ag 0 (inl rfl) t)).symm).symm.trans
   (by have h:=kx (f.comp (xd g k 1));rw[bn,Int.cast_zero] at h;exact h.symm))
 let m:ℝ→Prop:=fun y=>y∈Ioo (-1/8:ℝ) (9/8) ∧(0<k.1→zE < |y-1/4|)∧(k.1+1<max g 1→zE < |y-3/4|)
 have am:∀{y},m y→∀ x,e2 x y∈Ω:=fun {y} ⟨Y,hL,hR⟩ x =>
  ⟨fun hk=>(vH (hL hk) (by linarith[Y.1]) (by linarith[Y.2])).trans_le
   (by change _≤‖qG _‖;simpa[qG,zU] using qg (qG (e2 x y-zU)) 1),
   fun hk=>(vH (hR hk) (by linarith[Y.1]) (by linarith[Y.2])).trans_le
    (by change _≤‖qG _‖;simpa[qG,zS] using qg (qG (e2 x y-zS)) 1)⟩
 obtain⟨au,a4⟩:=qRp (ψ (e2 0 0))
 let l:ℝ→E2→ℝ:=fun e z =>au+zn (fun y=>ψ (e2 0 y)) 0 (z 1)+zn (fun x=>ψ (e2 x (z 1))) e (z 0)
 have aQ:∀{e},e=0∨e=1→∀ y,ψ (e2 e y)=ψ (e2 0 y):=fun he y =>
  he.elim (fun h=>h▸rfl) (fun h=>by simpa[h] using ao 0 y)
 have al:∀ a b,ContinuousOn (fun y=>ψ (e2 0 y)) (uIcc a b):=fun a b =>
  B.comp (q3 cc0 ci0).continuousOn fun y _=>ag 0 (inl rfl) y
 have ax:∀ e,e=0∨e=1→∀ z:E2,(∀ x∈uIcc e (z 0),e2 x (z 1)∈Ω) →xV (l e z)=ψ z:=fun e he z O=>by
  dsimp only[l];rw[map_add,map_add,show xV au=ψ (e2 0 0) from a4,w4 (al 0 (z 1)),
   w4 (α:=fun x=>ψ (e2 x (z 1))) (B.comp (q3 ci0 cc0).continuousOn O),aQ he,
   show e2 (z 0) (z 1)=z from qf rfl rfl];abel
 have aA:∀ e,e=0∨e=1→∀ z:E2,(∀ x∈uIcc e (z 0),e2 x (z 1)∈Ω) →ContinuousAt (l e) z:=fun e he z O=>by
  have M:z∈Ω:=(qf rfl rfl:e2 (z 0) (z 1)=z)▸O (z 0) right_mem_uIcc
  choose aj X aD using fun p:uIcc e (z 0)=>oMp.mp U _ (O p.1 p.2)
  obtain⟨F,ar⟩:=isCompact_uIcc.elim_nhds_subcover' (fun x hx=>ball x (aj ⟨x,hx⟩/2))
   fun x hx=>bNh x (half_pos (X ⟨x,hx⟩))
  obtain⟨r0,a5⟩:=qRp (ψ z);have az:ψ z∈jm r0:=a5▸x2 r0
  obtain⟨aI,a3,ah⟩:=Metric.mem_nhds_iff.mp (inter_mem (U.mem_nhds M)
   (((B z M).continuousAt (U.mem_nhds M)).preimage_mem_nhds ((zX r0).mem_nhds az)))
  obtain⟨aC,a6,_⟩:=mem_iUnion₂.mp (ar right_mem_uIcc);obtain⟨qm,_,aG⟩:=F.exists_min_image aj ⟨aC,a6⟩
  set δ:=min aI (aj qm/2);have av:0<δ:=lt_min a3 (half_pos (X qm))
  have aw:∀ x∈uIcc e (z 0),∀ y,|y-z 1| < δ→e2 x y∈Ω:=fun x hx y Y=>by
   obtain⟨q,bl,bf⟩:=mem_iUnion₂.mp (ar hx);have hx' : |x-q.1| < aj q/2:=by simpa[rDE] using bf
   have a9 : |y-z 1| < aj q/2:=Y.trans_le ((min_le_right _ _).trans (by linarith[aG q bl]))
   refine aD q (mem_ball.mpr ?_);rw[dEq,zF]
   exact(Real.sqrt_lt' (X q)).mpr (by
    simp only[pSA,cons_val_zero,cons_val_one]
    nlinarith[sq_abs (x-q.1),sq_abs (y-z 1),aNn (x-q.1),aNn (y-z 1)])
  have a0:∀{p q:E2},p∈ball z δ→q∈ball z δ →
   qx (fun t=>ψ ((1-t)•p+t•q))=kJ r0 (ψ q)-kJ r0 (ψ p):=fun {p q} Q hq=>by
   have hm:∀ t∈Icc (0:ℝ) 1,(1-t)•p+t•q∈ball z aI:=fun t ht =>
    bSB (min_le_left _ _) ((convex_ball z δ) Q hq (by linarith[ht.2]) ht.1 (by ring))
   simpa[comp_def] using zZ ((xE r0).comp (B.comp (by fun_prop) fun t ht=>(ah (hm t ht)).1)
    fun t ht=>(ah (hm t ht)).2) fun t _=>kI r0 _
  refine(((ca0 (y:=l e z)).add (((xE r0).continuousAt
   ((zX r0).mem_nhds az)).comp ((B z M).continuousAt (U.mem_nhds M)))).sub
   (ca0 (y:=kJ r0 (ψ z)))).congr
   (evM (bNh z av) fun w hw=>?_)
  have aE:‖w-z‖ < δ:=by simpa[dEq] using hw
  have ab : |w 1-z 1| < δ:=(qg (w-z) 1).trans_lt aE
  have aS:e2 (z 0) (w 1)∈ball z δ:=by rw[mem_ball,dEq,zF];simpa[sqrt_sq_eq_abs] using ab
  have af:zQ ψ e (z 0) (z 1) (w 1)=0:=vp (B.mono fun _ ⟨p,Q,bm⟩ =>
   bm▸aw p.1 Q.1 p.2 (by
    rcases mem_uIcc.mp Q.2 with ⟨_,_⟩ | ⟨_,_⟩ <;>
    exact abs_lt.mpr ⟨by linarith[(abs_lt.mp ab).1],by linarith[(abs_lt.mp ab).2]⟩))
  have hsy:zn (fun y=>ψ (e2 (z 0) y)) (z 1) (w 1)=kJ r0 (ψ (e2 (z 0) (w 1)))-kJ r0 (ψ z) :=
   (cAg qx (funext fun _=>cAg ψ (qf (by simp;ring) (by simp)))).trans (a0 (mBS av) aS)
  have hsx:zn (fun x=>ψ (e2 x (w 1))) (z 0) (w 0)=kJ r0 (ψ w)-kJ r0 (ψ (e2 (z 0) (w 1))) :=
   (cAg qx (funext fun _=>cAg ψ (qf (by simp) (by simp;ring)))).trans (a0 aS hw)
  have ba:=kH (α:=fun x=>ψ (e2 x (w 1))) (a:=e) (b:=z 0) (c:=w 0)
   (B.comp (q3 ci0 cc0).continuousOn fun x hx=>aw x hx _ ab)
   (B.comp (q3 ci0 cc0).continuousOn fun x hx=>(ah (bSB (min_le_left _ _) (mem_ball.mpr (by
     have bj:(x-z 0)^2≤(w 0-z 0)^2:=by rcases mem_uIcc.mp hx with ⟨_,_⟩ | ⟨_,_⟩<;>nlinarith
     rw[dEq,zF]
     exact(srL (show(e2 x (w 1)-z) 0^2+(e2 x (w 1)-z) 1^2≤‖w-z‖ ^ 2
      by rw[qJ];simpa using bj)).trans_lt (by rwa[sqrt_sq (nNg _)]))))).1)
  have bb:=kH (al 0 (z 1)) (al (z 1) (w 1));unfold zQ at af
  have hae:zn (fun y=>ψ (e2 e y)) (z 1) (w 1)=zn (fun y=>ψ (e2 0 y)) (z 1) (w 1) :=
   cAg qx (funext fun _=>aQ he _)
  change l e z+kJ r0 (ψ w)-kJ r0 (ψ z)=l e w;dsimp only[l];linarith
 let H:ℝ→ℝ:=fun y=>zn (fun x=>ψ (e2 x y)) 0 1
 have aB:∀{y1 y2},(∀ y∈uIcc y1 y2,m y)→H y1=H y2:=fun {y1 y2} Y=>by
  have hr:=vp (ψ:=ψ) (a1:=0) (a2:=1) (b1:=y1) (b2:=y2)
   (B.mono fun _ ⟨p,Q,he⟩=>he▸am (Y p.2 Q.2) p.1)
  have hv:zn (fun y=>ψ (e2 1 y)) y1 y2=zn (fun y=>ψ (e2 0 y)) y1 y2 :=
   cAg qx (funext fun _=>by simpa using ao 0 _)
  unfold zQ at hr;dsimp only[H];linarith
 have aZ:∀{c:ℝ},(c=1/4∨c=3/4) →zQ ψ (1/2-qk) (1/2+qk) (c-qk) (c+qk)=0→H (c-qk)=H (c+qk) :=
  fun {c} hc hwc=>by
   have aV:∀ a1 a2,0≤a1→a1≤a2→a2≤1→(a2≤1/2-qk∨1/2+qk≤a1) →
    zQ ψ a1 a2 (c-qk) (c+qk)=0:=fun a1 a2 h0 bu h1 O =>
    vp (B.mono fun _ ⟨p,Q,he⟩=>by
     rw[uIcc_of_le bu,uIcc_of_le (by linarith[N])] at Q
     have hx:zE < |p.1-1/2|:=O.elim (fun _=>lt_abs.mpr (inr (by linarith[Q.1.2,N,E])))
      (fun _=>lt_abs.mpr (inl (by linarith[Q.1.1,N,E])))
     exact he▸v2 g k (inl hx) (inl hx) ⟨h0.trans Q.1.1,Q.1.2.trans h1⟩
      (by rcases hc with rfl | rfl<;>exact⟨by linarith[Q.2.1,N],by linarith[Q.2.2,N]⟩))
   have aO:∀ y,(y=c-qk∨y=c+qk)→H y =zn (fun x=>ψ (e2 x y)) 0 (1/2-qk) +
    zn (fun x=>ψ (e2 x y)) (1/2-qk) (1/2+qk) +
    zn (fun x=>ψ (e2 x y)) (1/2+qk) 1:=fun y Y=>by
    have bd:m y:=by rcases hc with rfl | rfl<;>rcases Y with rfl | rfl <;>
     exact⟨⟨by norm_num [N],by norm_num [N]⟩,fun _=>by norm_num [N,E],fun _=>by norm_num [N,E]⟩
    have aq:∀ a b,ContinuousOn (fun x=>ψ (e2 x y)) (uIcc a b):=fun a b =>
     B.comp (q3 ci0 cc0).continuousOn fun x _=>am bd x
    dsimp[H];rw[←kH (aq 0 (1/2+qk)) (aq _ 1),←kH (aq 0 (1/2-qk)) (aq _ _)]
   have r1:=aV 0 _ le_rfl (by linarith) (by linarith) (inl le_rfl)
   have r2:=aV _ 1 (by linarith) (by linarith) le_rfl (inr le_rfl)
   have hv:zn (fun y=>ψ (e2 1 y)) (c-qk) (c+qk) =zn (fun y=>ψ (e2 0 y)) (c-qk) (c+qk) :=
    cAg qx (funext fun _=>by simpa using ao 0 _)
   unfold zQ at r1 r2 hwc;rw[aO _ (inl rfl),aO _ (inr rfl)];linarith
 have aL:∀{a b},-1/8<a→b<9/8→(b<1/4-zE∨1/4+zE<a) →
  (b<3/4-zE∨3/4+zE<a)→∀ s∈Icc a b,m s:=fun ha hb h1 h2 s O =>
  ⟨⟨ha.trans_le O.1,O.2.trans_lt hb⟩,
   fun _=>h1.elim (fun _=>lt_abs.mpr (inr (by linarith[O.2,E])))
    (fun _=>lt_abs.mpr (inl (by linarith[O.1,E]))),
   fun _=>h2.elim (fun _=>lt_abs.mpr (inr (by linarith[O.2,E])))
    (fun _=>lt_abs.mpr (inl (by linarith[O.1,E])))⟩
 have aY:H (1/4-qk)=0:=(aB (y1:=0) fun s O =>
  aL (a:=0) (b:=1/4-qk) (by norm_num) (by linarith[N])
   (inl (by linarith[N,E])) (inl (by linarith[N,E])) s
   (by rwa[uIcc_of_le (by linarith[N])] at O)).symm.trans a8
 have aX:H (1/4+qk)=0:=(aZ (inl rfl) bh).symm.trans aY
 have aW:H (3/4-qk)=0:=(aB (y1:=1/4+qk) fun s O =>
  aL (a:=1/4+qk) (b:=3/4-qk) (by linarith[N]) (by linarith[N])
   (inr (by linarith[N,E])) (inl (by linarith[N,E])) s
   (by rwa[uIcc_of_le (by linarith[N])] at O)).symm.trans aX
 have bp:H (3/4+qk)=0:=(aZ (inr rfl) bg).symm.trans aW;have bq:∀{y},m y→H y=0:=fun {y} Y=>by
  have ay:∀{c r s:ℝ},r∈uIcc s y→(s≤c∧y≤c∨c≤s∧c≤y) →
   zE < |s-c|→zE < |y-c|→zE < |r-c|:=fun hr bk O a9=>by
   rcases mem_uIcc.mp hr with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>rcases bk with ⟨a,b⟩ | ⟨a,b⟩
   · rw[abs_of_nonpos (by linarith)] at a9 ⊢;linarith
   · rw[abs_of_nonneg (by linarith)] at O ⊢;linarith
   · rw[abs_of_nonpos (by linarith)] at O ⊢;linarith
   · rw[abs_of_nonneg (by linarith)] at a9 ⊢;linarith
  have ap:∀ y0,H y0=0→y0∈Ioo (-1/8:ℝ) (9/8) →(y0≤1/4∧y≤1/4∨1/4≤y0∧1/4≤y) →
   (y0≤3/4∧y≤3/4∨3/4≤y0∧3/4≤y) →
   zE < |y0-1/4|→zE < |y0-3/4|→H y=0 :=
   fun y0 h0 an s1 s3 g1 g3=>(aB (y1:=y0) fun r hr =>
    ⟨(mem_uIcc.mp hr).elim (fun h=>⟨an.1.trans_le h.1,h.2.trans_lt Y.1.2⟩)
     (fun h=>⟨Y.1.1.trans_le h.1,h.2.trans_lt an.2⟩),
     fun hk=>ay hr s1 g1 (Y.2.1 hk),fun hk=>ay hr s3 g3 (Y.2.2 hk)⟩).symm.trans h0
  rcases le_or_gt y (1/4) with h1 | h1
  · exact ap _ aY ⟨by linarith,by linarith⟩ (inl ⟨by linarith,h1⟩)
     (inl ⟨by linarith,by linarith⟩) (by norm_num [N,E]) (by norm_num [N,E])
  · rcases le_or_gt y (1/2) with h2 | h2
    · exact ap _ aX ⟨by linarith,by linarith⟩ (inr ⟨by linarith,h1.le⟩)
       (inl ⟨by linarith,by linarith⟩) (by norm_num [N,E]) (by norm_num [N,E])
    · rcases le_or_gt y (3/4) with h3 | h3
      · exact ap _ aW ⟨by linarith,by linarith⟩ (inr ⟨by linarith,by linarith⟩)
         (inl ⟨by linarith,h3⟩) (by norm_num [N,E]) (by norm_num [N,E])
      · exact ap _ bp ⟨by linarith,by linarith⟩ (inr ⟨by linarith,by linarith⟩)
         (inr ⟨by linarith,h3.le⟩) (by norm_num [N,E]) (by norm_num [N,E])
 let F0:E2→ℝ:=fun z=>if z 0≤1/2 then l 0 z else l 1 z
 have aH:∀ z∈Ω,z 0∈Ioo (-1/8:ℝ) (9/8)→z 1∈Ioo (-1/8:ℝ) (9/8) →ContinuousAt F0 z:=fun z hz ak bc=>by
  rcases lt_trichotomy (z 0) (1/2) with aT | heq | hgt
  · exact(aA 0 (inl rfl) z (kp g k 0 hz ak (inl ⟨rfl,aT.le⟩))).congr
     (evM ((isOpen_lt (qN 0) cc0).mem_nhds aT) fun w (hw:w 0<1/2)=>(if_pos hw.le).symm)
  · have aK:m (z 1):=⟨bc,fun hk=>(hz.1 hk).trans_le (k4 heq),fun hk=>(hz.2 hk).trans_le (k4 heq)⟩
    have aR:∀(P:Prop) (c:ℝ),IsOpen {y:ℝ | P→zE < |y-c|}:=fun P c=>by
     by_cases hP:P
     · simp only[hP,forall_const];exact isOpen_lt cc0 (continuous_abs.comp (ci0.sub cc0))
     · simp[hP]
    refine(aA 0 (inl rfl) z fun x _=>am aK x).congr (evM
     (((isOpen_Ioo.inter ((aR _ _).inter (aR _ _))).preimage (qN 1)).mem_nhds aK)
     fun w (hw:m (w 1))=>?_)
    have hc:∀ a b,ContinuousOn (fun x=>ψ (e2 x (w 1))) (uIcc a b):=fun a b =>
     B.comp (q3 ci0 cc0).continuousOn fun x _=>am hw x
    dsimp only[F0];split_ifs;· rfl
    dsimp only[l];rw[←kH (hc 0 1) (hc 1 (w 0)),
     show zn (fun x=>ψ (e2 x (w 1))) 0 1=H (w 1) from rfl,bq hw,zero_add]
  · exact(aA 1 (inr rfl) z (kp g k 1 hz ak (inr ⟨rfl,hgt.le⟩))).congr
     (evM ((isOpen_lt cc0 (qN 0)).mem_nhds hgt) fun w (hw:1/2<w 0)=>(if_neg hw.not_ge).symm)
 have bs:∀ u v,u∈Ioo (-1/8:ℝ) (1/8)→F0 (e2 (u+1) v)=F0 (e2 u v):=fun u v hu=>by
  dsimp only[F0,l];rw[if_neg (by simp only[cons_val_zero];linarith[hu.1]),
   if_pos (by simp only[cons_val_zero];linarith[hu.2])];simp only[cons_val_zero,cons_val_one]
  congr 1;simpa only[zero_add,ao] using wG (α:=fun x=>ψ (e2 x v)) 0 u 1
 have br:∀ u v,F0 (e2 u (v+1))=F0 (e2 u v):=fun u v=>by
  have bi:zn (fun y=>ψ (e2 0 y)) 0 (v+1)=zn (fun y=>ψ (e2 0 y)) 0 v:=by
   rw[←kH (al 0 1) (al 1 (v+1)),a7,zero_add]
   simpa[zero_add,aP] using wG (α:=fun y=>ψ (e2 0 y)) 0 v 1
  simp only[F0,l,cons_val_zero,cons_val_one,bi,aP];rfl
 have hsh:∀(x:E2) (a b:ℤ),x∈Ω→e2 (x 0-a) (x 1-b)∈Ω:=fun x a b hx=>by
  have he:qd (e2 (x 0-a) (x 1-b))=qd x:=qh.mpr ⟨-a,-b,qf
   (by simp only[sub_apply,cons_val_zero,qa,Int.cast_neg];ring)
   (by simp only[sub_apply,cons_val_one,cons_val_zero,qa,Int.cast_neg];ring)⟩
  change qP g k _;rwa[he]
 obtain⟨bt,ar⟩:=wV0 hsh aH bs br;let Gt:qr→ℝ:=qLf (s:=k3) _ bt
 refine⟨fun p=>Gt p.1,continuous_iff_continuousAt.mpr fun⟨p,Q⟩=>tendsto_def.mpr fun V hV=>?_,
  fun⟨p,Q⟩=>?_⟩
 · have ho:IsOpen (Gt ⁻¹' interior V ∩ {q | qP g k q}):=isOpen_coinduced.mpr
    (isOpen_iff_mem_nhds.mpr fun y ⟨h1,h2⟩=>inter_mem
     ((ar y h2).preimage_mem_nhds (isOpen_interior.mem_nhds h1)) (U.mem_nhds h2))
   exact mem_of_superset ((ho.preimage csv).mem_nhds
    ⟨mem_interior_iff_mem_nhds.mpr hV,Q⟩) fun _ hq=>interior_subset (s:=V) hq.1
 · obtain⟨x,rfl⟩:=qRp p;set a:=floor (x 0);set b:=floor (x 1)
   let z:E2:=e2 (x 0-a) (x 1-b);have M:z∈Ω:=hsh x a b Q
   have aJ:x=z+qa a b:=qf (by simp only[PiLp.add_apply,z,cons_val_zero,qa];ring)
    (by simp only[PiLp.add_apply,z,cons_val_one,cons_val_zero,qa];ring)
   have ak:z 0∈Ioo (-1/8:ℝ) (9/8):=⟨lt_of_lt_of_le (by norm_num) (sub_nonneg.mpr (floor_le _)),
    (sub_lt_iff_lt_add'.mpr (lt_floor_add_one _)).trans (by norm_num)⟩
   have hF:xV (F0 z)=ψ z:=by
    dsimp only[F0];split_ifs with h
    · exact ax 0 (inl rfl) z (kp g k 0 M ak (inl ⟨rfl,h⟩))
    · exact ax 1 (inr rfl) z (kp g k 1 M ak (inr ⟨rfl,le_of_not_ge h⟩))
   exact hF.trans ((ac z a b).symm.trans ((cAg ψ aJ.symm).trans (aa x Q)))
private lemma j9 (g : ℕ) : Injective (kD g) := by
 rw[injective_iff_map_eq_zero]
 intro z;refine inductionOn' z fun f hf=>(eq_zero_iff f).mpr ?_
 have hd:∀ k ε,jN (f.comp (xd g k ε))=0:=fun k ε=>cFn hf (k,ε)
 choose G ab x using fun k=>wV k (hd k 0) (hd k 1)
 have O:∀(k:Fin (max g 1)) {w:E2},zE<‖w‖→‖w‖ < xc →
  qP g k (qd (zS+w)):=fun k {w} hw1 hw2=>by
  have hR:=qE zS (hw2.trans (by change (1/16:ℝ)<1/2;norm_num));have hL:=q0 (qd (zS+w));rw[hR] at hL
  exact⟨fun _=>by linarith[show(zE:ℝ)=1/64 from rfl,show(xc:ℝ)=1/16 from rfl],fun _=>hR▸hw1⟩
 have P:∀(k:Fin (max g 1)) {w:E2},zE<‖w‖→‖w‖ < xc →
  qP g k (qd (zU+w)):=fun k {w} hw1 hw2=>by
  have hL:=qE zU (hw2.trans (by change (1/16:ℝ)<1/2;norm_num));have hR:=q0 (qd (zU+w));rw[hL] at hR
  exact⟨fun _=>hL▸hw1,fun _=>by linarith[show(zE:ℝ)=1/64 from rfl,show(xc:ℝ)=1/16 from rfl]⟩
 let c:E2:=e2 qk 0;have S:zE<‖c‖∧‖c‖ < xc:=by
  have:‖c‖=qk:=by rw[zF];simp[c,sqrt_sq (show(0:ℝ)≤qk by unfold qk;norm_num)]
  rw[this];unfold zE qk xc;constructor<;>norm_num
 have ae:∀(j:ℕ),∃ m:ℤ,∀(hj:j+1<max g 1) {w:E2} (h1:zE<‖w‖) (h2:‖w‖ < xc),
   G ⟨j,Nat.lt_of_succ_le hj.le⟩ ⟨qd (zS+w),O _ h1 h2⟩ -
   G ⟨j+1,hj⟩ ⟨qd (zU+zl w),P _ (qQ h1 h2).1 (qQ h1 h2).2⟩=m:=by
  intro j;by_cases hj:j+1<max g 1
  · let s:Fin (max g 1):=⟨j,Nat.lt_of_succ_le hj.le⟩;let r:Fin (max g 1):=⟨j+1,hj⟩
    let A:Set E2:={w | zE<‖w‖∧‖w‖ < xc}
    have hA:IsOpen A:=(isOpen_lt cc0 continuous_norm).inter (isOpen_lt continuous_norm cc0)
    let B:A→ℝ:=fun z=>G s ⟨qd (zS+z.1),O s z.2.1 z.2.2⟩
    let y:A→ℝ:=fun z =>G r ⟨qd (zU+zl z.1),P r (qQ z.2.1 z.2.2).1 (qQ z.2.1 z.2.2).2⟩
    have N:Continuous B:=(ab s).comp (cSMk (continuous_quot_mk.comp (cc0.add csv)) _)
    have M:Continuous y:=(ab r).comp (cSMk (continuous_quot_mk.comp (cc0.add
      (continuous_iff_continuousAt.mpr fun z =>
       (zY (norm_ne_zero_iff.mp (lt_trans (by unfold zE;norm_num:(0:ℝ)<zE)
        z.2.1).ne')).1.continuousAt.comp
        continuous_subtype_val.continuousAt))) _)
    have Y:∀ z:A,xV (B z-y z)=0:=fun z=>by
     rw[map_sub,x,x,sub_eq_zero];congr 1;exact qSd (inr (inl ⟨rfl,z.1,z.2.1,z.2.2,rfl,rfl⟩))
    have ad:∀ z:A,∀ᶠ u in 𝓝 z,B u-y u=B z-y z:=fun z=>by
     obtain⟨m,Q⟩:=zb.mp (Y z)
     filter_upwards[(N.sub M).continuousAt.preimage_mem_nhds
      (bNh (B z-y z) (by norm_num:(0:ℝ)<1/2))] with u hu
     obtain⟨n,hn⟩:=zb.mp (Y u);rw[sub_zero] at hn Q;have hd : |(n:ℝ)-(m:ℝ)| < 1:=by
      have h' : |(B u-y u)-(B z-y z)| < 1/2:=by
       simpa only[mem_preimage,Pi.sub_apply,mem_ball,rDE] using hu
      rw[hn,Q] at h';exact h'.trans (by norm_num)
     have hnm:n=m:=sub_eq_zero.mp (abs_lt_one_iff.mp (by exact_mod_cast hd));rw[hn,Q,hnm]
    let _:PreconnectedSpace A:=isPreconnected_iff_preconnectedSpace.mp wq;let z0:A:=⟨c,S⟩
    obtain⟨m,Q⟩:=zb.mp (Y z0);refine⟨m,fun _ {w} h1 h2=>?_⟩;let S0:Set A:={z | B z-y z=B z0-y z0}
    have au:IsOpen S0:=isOpen_iff_mem_nhds.mpr fun z (hz:B z-y z=_)=>by
     filter_upwards[ad z] with u hu;exact hu.trans hz
    have X:S0=Set.univ:=(isClopen_iff.mp ⟨isClosed_eq (N.sub M) cc0,au⟩).resolve_left
     (nonempty_iff_ne_empty.mp ⟨z0,rfl⟩)
    have ac:(⟨w,h1,h2⟩:A)∈S0:=X.symm▸trivial;exact ac.trans (by linarith[Q])
  · exact⟨0,fun h=>absurd h hj⟩
 choose m Q using ae
 let E:ℕ→ℤ:=fun n=>∑ j∈range n,m j;let Fraw:vS g→ℝ:=fun a=>G a.1.1 ⟨a.1.2,a.2⟩+(E a.1.1.1:ℝ)
 have l:Continuous Fraw:=continuous_iff_continuousAt.mpr fun a=>by
  rw[continuousAt_def];intro V hV
  have al:ContinuousAt (fun q : {p:qr | qP g a.1.1 p} =>
   G a.1.1 q+(E a.1.1.1:ℝ)) ⟨a.1.2,a.2⟩ :=
   ((ab a.1.1).add cc0).continuousAt
  obtain⟨W_,aq,ap,an⟩:=_root_.mem_nhds_iff.mp (al hV);obtain⟨U,ar,ah⟩:=isOpen_induced_iff.mp ap
  have ao:a.1.2∈U:=by have:(⟨a.1.2,a.2⟩ : {p | qP g a.1.1 p})∈Subtype.val ⁻¹' U:=ah▸an;exact this
  have hN:IsOpen {b:vS g | b.1.1=a.1.1∧b.1.2∈U} :=
   ((isOpen_discrete ({a.1.1}:Set _)).preimage (cf1.comp csv)).inter
    (ar.preimage (cf2.comp csv))
  refine mem_of_superset (hN.mem_nhds ⟨rfl,ao⟩) fun b ⟨ag,af⟩=>?_
  rcases a with ⟨⟨ka,pa⟩,ha⟩;rcases b with ⟨⟨kb,pb⟩,hb⟩
  dsimp only at ag af;subst ag;exact aq (ah.symm▸af)
 let F:C(qy g,ℝ):=⟨qLf Fraw fun a b am=>by
  rcases am with rfl | ⟨hi,w,h1,h2,ha,hb⟩ | ⟨hi,w,h1,h2,ha,hb⟩
  · rfl
  · rcases a with ⟨⟨⟨j,aj⟩,pa⟩,haok⟩;rcases b with ⟨⟨⟨j2,aa⟩,pb⟩,hbok⟩
    dsimp only at hi ha hb;subst hi ha hb;have ak:=Q j aa h1 h2
    have ai:(E (j+1):ℝ)=(E j:ℝ)+m j:=by dsimp only[E];rw[sum_range_succ];push_cast;rfl
    dsimp only[Fraw];linarith
  · rcases a with ⟨⟨⟨j2,aa⟩,pa⟩,haok⟩;rcases b with ⟨⟨⟨j,aj⟩,pb⟩,hbok⟩
    dsimp only at hi ha hb;subst hi ha hb;have ak:=Q j aa h1 h2
    have ai:(E (j+1):ℝ)=(E j:ℝ)+m j:=by dsimp only[E];rw[sum_range_succ];push_cast;rfl
    dsimp only[Fraw];linarith,cql _ l⟩
 refine⟨F,fun p=>inductionOn' p fun a=>?_⟩
 change xV (G a.1.1 ⟨a.1.2,a.2⟩+(E a.1.1.1:ℝ))=f (vW a);rw[ws,x]
private def jz {g : ℕ} (hg : 1 ≤ g) :
 jg (qy g) ≃+ (Fin (2*g)→ℤ) :=
 let c:Fin (max g 1)×Fin 2 ≃ Fin (2*g) :={
   toFun:=fun p=>⟨2*p.1.1+p.2.1,by have:=p.1.2;have:=p.2.2;omega⟩
   invFun:=fun i=>(⟨i.1/2,by omega⟩,⟨i.1 % 2,by omega⟩)
   left_inv:=fun⟨⟨a,_⟩,⟨b,hb⟩⟩=>pEx (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
   right_inv:=fun⟨i,_⟩=>Fin.ext (by dsimp;omega) }
 (AddEquiv.ofBijective (kD g) ⟨j9 g,jT g⟩).trans {
   toFun:=fun v i=>v (c.symm i)
   invFun:=fun w p=>w (c p)
   left_inv:=fun v=>funext fun p=>cAg v (c.left_inv p)
   right_inv:=fun w=>funext fun i=>cAg w (c.right_inv i)
   map_add':=fun _ _=>rfl }
private lemma ym {g c : ℕ} (h1 : 1 ≤ g) (h2 : 1 ≤ c)
 (h : Nonempty (qy g ≃ₜ qy c)) : g = c := by
 obtain⟨φ⟩:=h;let e:(Fin (2*c)→ℤ) ≃+ (Fin (2*g)→ℤ) :=(jz h2).symm.trans ((va φ).trans (jz h1))
 let P:∀ n:ℕ,Type:=fun n =>{f:(Fin n→ℤ) →+ ℤ ⧸ zmultiples (2:ℤ) // True}
 let s:(ℤ ⧸ zmultiples (2:ℤ)) ≃ Bool :={
   toFun z:=Quotient.liftOn' z (fun k=>k % 2 != 0) fun a b r=>by
    rw[leftRel_apply,mem_zmultiples_iff] at r
    obtain⟨m,E⟩:=r;simp only[zsmul_eq_mul] at E;have:b % 2=a % 2:=by omega
    rw[this]
   invFun:=fun b=>qMk (if b then 1 else 0)
   left_inv:=fun z=>inductionOn' z fun k=>by
    change qMk (if (k % 2 != 0) then (1:ℤ) else 0)=qMk k
    rw[qEq,mem_zmultiples_iff]
    rcases Int.emod_two_eq_zero_or_one k with F | h1
    · simp only[F,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,smul_eq_mul];exact⟨k/2,by omega⟩
    · simp only[h1,bne_iff_ne,ne_eq,one_ne_zero,not_false_eq_true,↓reduceIte,smul_eq_mul]
      exact⟨k/2,by omega⟩
   right_inv:=fun b=>by cases b<;>rfl }
 let l:∀ n:ℕ,((Fin n→ℤ) →+ ℤ ⧸ zmultiples (2:ℤ)) ≃ (Fin n→Bool) :=
  fun n =>
  {
   toFun:=fun p i=>s (p (Pi.single i 1))
   invFun:=fun b =>{
     toFun:=fun v=>∑ i:Fin n,v i•s.symm (b i)
     map_zero':=by simp
     map_add':=fun u v=>by simp[add_zsmul,sum_add_distrib] }
   left_inv:=fun p=>AddMonoidHom.ext fun v=>by
    have B:v=∑ i:Fin n,v i•Pi.single i (1:ℤ) :=funext fun j=>by simp[Pi.single_apply]
    have h2:=cAg p B;rw[map_sum] at h2;simp only[map_zsmul] at h2
    exact(sum_congr rfl fun i _=>by
     change v i•s.symm (s (p (Pi.single i 1)))=_;rw[s.symm_apply_apply]).trans
     h2.symm
   right_inv:=fun b=>funext fun i=>by simp[Pi.single_apply] }
 let q:((Fin (2*g)→ℤ) →+ ℤ ⧸ zmultiples (2:ℤ)) ≃
  ((Fin (2*c)→ℤ) →+ ℤ ⧸ zmultiples (2:ℤ)) :=
  {
   toFun:=fun p=>p.comp e.toAddMonoidHom
   invFun:=fun p=>p.comp e.symm.toAddMonoidHom
   left_inv:=fun p=>AddMonoidHom.ext fun v=>by simp
   right_inv:=fun p=>AddMonoidHom.ext fun v=>by simp }
 let x:(Fin (2*g)→Bool) ≃ (Fin (2*c)→Bool) :=(l (2*g)).symm.trans (q.trans (l (2*c)))
 have y:=Fintype.card_congr x;simp only[Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at y
 have:=Nat.pow_right_injective (by norm_num:1<2) y
 omega
private lemma kz {c x : E2} (a : c 0 = 1 / 2)
 (g : |x 0 - (round (x 0) : ℤ)| < 3 / 8) : (1 / 8 : ℝ) ≤ qA c (qd x) := by
 refine le_trans ?_ (qg (qG (x-c)) 0)
 simp only[qG,pSA,a,cons_val_zero];have f:=zC (round (x 0)-round (x 0-1/2))
 rw[show(1/2:ℝ)-((round (x 0)-round (x 0-1/2):ℤ):ℝ) =
  (x 0-(round (x 0):ℝ))-(x 0-1/2-(round (x 0-1/2):ℝ)) by push_cast;ring] at f
 have b:=abs_sub_le (x 0-(round (x 0):ℝ)) 0 (x 0-1/2-(round (x 0-1/2):ℝ))
 rw[sub_zero,zero_sub,abs_neg] at b;linarith only[f,b,show |x 0-(round (x 0):ℝ)| < 3/8 from g]
private lemma kr (g : ℕ) {x : E2} (a : |x 0 - (round (x 0) : ℤ)| < 3 / 8) :
 qP g ⟨0,nMR g 1⟩ (qd x)∧xK g ⟨0,nMR g 1⟩ x=1 :=
 ⟨⟨fun h=>(Nat.lt_irrefl 0 h).elim,fun _=>lLe (by unfold zE;norm_num) (kz rfl a)⟩,
  (xl g _).2.2 x a.le⟩
private def jH : qr → ℝ :=
 qLf (s:=k3) (fun x:E2=>min (3/8) |x 0-(round (x 0):ℤ)|) fun x y ⟨c,_,h⟩=>by
   have a:x 0=y 0+(c:ℝ):=by have:=cAg (· 0) h;simp at this;linarith
   rw[a,vd];push_cast;congr 2;ring
private def xz (g : ℕ) : C(qy g, ℝ) where
 toFun:=qLf (fun a:vS g=>if a.1.1.1=0 then jH a.1.2 else 3/8) fun a b r=>by
   have l:∀ c w:E2,c 0=1/2 → ‖w‖ < xc→jH (qd (c+w))=3/8 :=
    fun c w q s=>min_eq_left (le_of_not_gt fun p=>by
     have m:=kz q p;rw[qE c (s.trans (by unfold xc;norm_num))] at m
     unfold xc at s;linarith only[m,s])
   have k:∀(u v:vS g) (w:E2),zE<‖w‖ → ‖w‖ < xc →u.1.2=qd (zS+w)→v.1.2=qd (zU+zl w) →
    (if u.1.1.1=0 then jH u.1.2 else 3/8) =
    (if v.1.1.1=0 then jH v.1.2 else 3/8):=fun u v w h f hu x=>by
    rw[hu,x,l zS w rfl f,l zU (zl w) rfl (qQ h f).2]
    split_ifs<;>rfl
   rcases r with rfl | ⟨_,w,h,f,ha,hb⟩ | ⟨_,w,h,f,ha,hb⟩
   · rfl
   · exact k a b w h f ha hb
   · exact(k b a w h f ha hb).symm
 continuous_toFun:=by
  have n:Continuous jH:=cql _ (cc0.min (vB.comp (qN 0)))
  refine cql _ (continuous_iff_continuousAt.mpr fun a =>
   (by
    by_cases h0:a.1.1.1=0<;>simp only[h0,↓reduceIte]
    · exact(n.comp (cf2.comp csv)).continuousAt
    · exact ca0 :
    ContinuousAt (fun b:vS g=>if a.1.1.1=0 then jH b.1.2 else 3/8) a).congr ?_)
  filter_upwards[((isOpen_discrete ({a.1.1}:Set _)).preimage
   (cf1.comp csv)).mem_nhds rfl] with b hb
  rw[show b.1.1=a.1.1 from hb]
private def qw (g : ℕ) (x : E2) : qy g := by
 classical
 exact if hx : |x 0-(round (x 0):ℤ)| < 3/8 then vW ⟨(⟨0,nMR g 1⟩,qd x),(kr g hx).1⟩
  else kn g ⟨0,nMR g 1⟩
private lemma kZ (g : ℕ) {a : E2} (m : |a 0 - (round (a 0) : ℤ)| < 3 / 8) : ∃(l:ℝ) (_:0<l) (h:l≤1/4)
  (n:∀ y∈ball a l,qP g ⟨0,nMR g 1⟩ (qd y)),
  (∀ y∈ball a l,|y 0-(round (y 0):ℤ)| < 3/8 ∧qw g y=(qq g ⟨0,nMR g 1⟩ a l h n).symm y ∧
   xK g ⟨0,nMR g 1⟩ y=1):=by
 set k:ℝ:=min (1/4) (3/8-|a 0-(round (a 0):ℤ)|);have f:0<k:=lt_min (by norm_num) (by linarith)
 have b:∀ y∈ball a k,|y 0-(round (y 0):ℤ)| < 3/8:=fun y c=>by
  have hd : |y 0-a 0| < k:=(qg (y-a) 0).trans_lt (by rwa[mem_ball,dEq] at c)
  have h1 : |y 0-(round (y 0):ℝ)|≤|y 0-a 0| + |a 0-(round (a 0):ℝ)| :=
   (vm (y 0) (round (a 0))).trans (by
    rw[show y 0-(round (a 0):ℝ)=(y 0-a 0)+(a 0-(round (a 0):ℝ)) by ring]
    exact abs_add_le _ _)
  have h2:k≤3/8-|a 0-(round (a 0):ℤ)|:=min_le_right _ _;linarith
 refine⟨k,f,min_le_left _ _,fun y c=>(kr g (b y c)).1,fun y c=>⟨b y c,?_,(kr g (b y c)).2⟩⟩
 unfold qw;rw[dif_pos (b y c),qX c]
private lemma xu (g : ℕ) {a : E2} (c : |a 0 - (round (a 0) : ℤ)| < 3 / 8) :
 ContMDiffAt I2 I2 ∞ (qw g) a:=by
 obtain⟨l,b,f,h,k⟩:=kZ g c;set e:=qq g ⟨0,nMR g 1⟩ a l f h
 have he:e∈atlas E2 (qy g):=⟨_,_,_,_,_,rfl⟩
 exact(cSM (sMA he) (qi.symm▸mBS b)).congr_of_eventuallyEq (evM (iOB.mem_nhds (mBS b))
   fun y m=>(k y m).2.1)
private lemma vP (g m : ℕ) {x : E2} (G : |x 0 - (round (x 0) : ℤ)| < 3 / 8) (u : E2) :
 (q1 g).inner (qw g x) (mfderiv I2 I2 (qw g) x u) (mfderiv I2 I2 (qw g) x u)=u 0^2+u 1^2 ∧
 (qI g m).inner (qw g x) (mfderiv I2 I2 (qw g) x u) (mfderiv I2 I2 (qw g) x u) =
  zu m (x 0) (x 1)^2*u 0^2+u 1^2:=by
 obtain⟨B,l,hδ1,hok,f⟩:=kZ g G;set e:=qq g ⟨0,nMR g 1⟩ x B hδ1 hok
 have he:e∈atlas E2 (qy g):=⟨_,_,_,_,_,rfl⟩;have c:x∈ball x B:=mBS l
 have s:mfderiv I2 I2 (qw g) x=mfderiv I2 I2 e.symm x :=(((cSM (sMA he)
   (qi.symm▸c)).mdifferentiableAt qe).hasMFDerivAt.congr_of_eventuallyEq
   (evM (iOB.mem_nhds c) fun y F=>(f y F).2.1)).mfderiv
 have hb:=vf g cd0 (fun _=>z1p) (fun _ _ _=>rfl) (fun _ _=>rfl) (hδ1:=hδ1) (hok:=hok) c u u
 have N:=vf g ((qO m).1.pow 2) (fun z=>sq_pos_of_pos (lLe z1p ((qO m).2.1 (z 0) (z 1))))
  (fun z a b=>cAg (· ^ 2) ((qO m).2.2.1 z a b))
  (fun z E=>by
   rw[(qO m).2.2.2.1 (z 0) (z 1) ((one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast (show 4≤m+8 by omega))).trans E),one_pow])
  (hδ1:=hδ1) (hok:=hok) c u u
 have h:qw g x=e.symm x:=(f x c).2.1
 have n:∀(M:qB (qy g)) (q:qy g) (_:q=e.symm x) (r:E2 →L[ℝ] TSp I2 q) (p:E2 →L[ℝ] TSp I2 (e.symm x)),
  (∀ w:E2,(r w:E2)=(p w:E2)) →
  M.inner q (r u) (r u)=M.inner (e.symm x) (p u) (p u):=by
  rintro M _ rfl r p hT;rw[show r u=p u from hT u]
 have k:∀ w:E2,(mfderiv I2 I2 (qw g) x w:E2) =(mfderiv I2 I2 e.symm x w:E2):=by
  intro w;exact cAg (fun T=>(T w:E2)) s
 refine⟨(n (q1 g) _ h _ _ k).trans ?_,(n (qI g m) _ h _ _ k).trans ?_⟩
 · exact hb.trans (by rw[(f x c).2.2];simp only[ite_true];ring)
 · exact N.trans (by rw[(f x c).2.2];simp only[ite_true];ring)
private lemma kS (g m : ℕ) (p : qy g) (v : TSp I2 p) : (q1 g).inner p v v≤(qI g m).inner p v v ∧
  (1/((m+8:ℕ):ℝ)<xz g p →(qI g m).inner p v v=(q1 g).inner p v v):=by
 let d:=qY g p;let y:=chartAt E2 p p;let a:=xK g d.1 y;let w:E2:=mfderiv I2 I2 (chartAt E2 p) p v
 have h:0<a:=((xl g d.1).2.1 y
  (d.2.2.2.2.1 y (qi▸(chartAt E2 p).map_source (mCS E2 p)))).1
 have k:1≤(if d.1.1=0 then zu m (y 0) (y 1)^2 else 1):=by
  split_ifs
  · exact one_le_pow₀ ((qO m).2.1 (y 0) (y 1))
  · exact le_rfl
 refine⟨?_,fun f=>?_⟩
 · change vu (a*if d.1.1=0 then 1 else 1) a w w ≤
    vu (a*if d.1.1=0 then zu m (y 0) (y 1)^2 else 1) a w w
   simp only[vu,LinearMap.coe_mk,AddHom.coe_mk,ite_self]
   have hm:=mlR (mlL k h.le) (mul_self_nonneg (w 0));linarith
 · have h1:(if d.1.1=0 then zu m (y 0) (y 1)^2 else 1)=1:=by
    split_ifs with n
    · have b:p=vW ⟨(d.1,qd y),d.2.2.2.2.1 y
       (qi▸(chartAt E2 p).map_source (mCS E2 p))⟩:=by
       have l:(chartAt E2 p).symm y=p:=(chartAt E2 p).left_inv (mCS E2 p)
       exact l.symm.trans (qX (qi▸(chartAt E2 p).map_source (mCS E2 p)))
      have c:xz g p=min (3/8) |y 0-(round (y 0):ℤ)|:=by
       rw[b];change (if d.1.1=0 then min (3/8) |y 0-(round (y 0):ℤ)| else 3/8)=_;rw[if_pos n]
      rw[c] at f;rw[(qO m).2.2.2.1 (y 0) (y 1) (f.trans_le (min_le_right _ _)).le,one_pow]
    · rfl
   change vu (a*if d.1.1=0 then zu m (y 0) (y 1)^2 else 1) a w w =
    vu (a*if d.1.1=0 then 1 else 1) a w w
   simp only[h1,ite_self]
private lemma wo {g : ℕ} (M : qB (qy g)) {γ : ℝ → qy g}
 (k : ContMDiff I1 I2 ∞ γ) {a b : ℝ} (n : a ≤ b) :
 ql M (γ a) (γ b)≤∫ t in a..b,√(M.inner (γ t)
  (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ))):=by
 let c:ℝ→ℝ:=fun s=>a+s*(b-a);have h:ContMDiff I1 I1 ∞ c :=(cd0.add (cdi.mul cd0)).contMDiff
 have m:=zv M (k.comp h);have z:(γ∘c) 0=γ a:=by simp[c]
 have h1:(γ∘c) 1=γ b:=by simp[c]
 rw[z,h1] at m;refine m.trans_eq ?_
 let f:ℝ→ℝ:=fun t=>√(M.inner (γ t) (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ)))
 have p:∀ s:ℝ,√(M.inner (γ (c s))
  (mfderiv I1 I2 (γ∘c) s (1:ℝ)) (mfderiv I1 I2 (γ∘c) s (1:ℝ))) =
  (b-a)*f (c s):=fun s=>by
  have r:=mfderiv_comp s ((k.contMDiffAt).mdifferentiableAt qe)
   ((h.contMDiffAt).mdifferentiableAt qe)
  have q:mfderiv I1 I1 c s (1:ℝ)=b-a:=by
   have x:HasDerivAt c (b-a) s:=by simpa[c] using((dId s).mul_const (b-a)).const_add a
   rw[mfderiv_eq_fderiv];exact x.hasFDerivAt.fderiv.symm▸one_smul ℝ (b-a)
  have y:mfderiv I1 I2 (γ∘c) s (1:ℝ) =(b-a)•mfderiv I1 I2 γ (c s) (1:ℝ):=by
   exact(cAg (fun L=>L (1:ℝ)) r).trans (by
    let L:ℝ →L[ℝ] E2:=mfderiv I1 I2 γ (c s)
    exact(cAg L (q.trans (mul_one (b-a)).symm)).trans (L.map_smul (b-a) (1:ℝ)))
  rw[y,map_smul₂,map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,
   ←sq,sqrt_mul (sqN _),sqrt_sq (sub_nonneg.mpr n)]
 rw[show xD M (γ∘c)=∫ s in 0..1,(b-a)*f (c s) from iCg fun s _=>p s]
 rcases eq_or_lt_of_le n with rfl | l
 · simp only[sub_self,zero_mul,integral_const,smul_eq_mul,mul_zero,integral_same]
 · rw[iCl,
    show(fun s=>f (c s))=fun s=>f ((b-a)*s+a) from funext fun s=>cAg f (by dsimp[c];ring),
    integral_comp_mul_add (fun s=>f s) (sub_pos.mpr l).ne',
    smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,
    mul_inv_cancel_left₀ (sub_pos.mpr l).ne']
private lemma wp (g m : ℕ) {a b : E2} (ha : |a 0| ≤ 1 / ((m + 8 : ℕ) : ℝ))
 (hb : |b 0| ≤ 1 / ((m + 8 : ℕ) : ℝ)) :
 ql (qI g m) (qw g a) (qw g b) ≤ |b 1-a 1| + 3/((m+8:ℕ):ℝ):=by
 set M:=m+8;have s:(0:ℝ)<M:=by positivity
 have h1M:1/(M:ℝ)≤1/8 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 8≤M by omega))
 let f:=smoothTransition;have N:∀ x:ℝ,|x|≤1/(M:ℝ)→|x-(round x:ℤ)| < 3/8:=fun x hx=>by
  rw[qs (k:=0) (by simp;linarith),Int.cast_zero,sub_zero];linarith
 have r:∀(p q:E2),|p 0|≤1/(M:ℝ)→|q 0|≤1/(M:ℝ) →(p 0=q 0∨∃ k:ℤ,p 1=(k:ℝ)/M∧q 1=(k:ℝ)/M) →
  ql (qI g m) (qw g p) (qw g q)≤|q 0-p 0| + |q 1-p 1| :=
  fun p q V U hc=>by
   let c:ℝ→E2:=fun t=>e2 ((1-f t)*p 0+f t*q 0) ((1-f t)*p 1+f t*q 1)
   have E:ContDiff ℝ ∞ c:=qC (((cd0.sub qS).mul cd0).add (qS.mul cd0))
    (((cd0.sub qS).mul cd0).add (qS.mul cd0))
   have n:∀ t,|(c t) 0-(round ((c t) 0):ℤ)| < 3/8:=fun t=>N _ (by
    have s0:=smoothTransition.nonneg t;have Y:=smoothTransition.le_one t
    dsimp only[c,cons_val_zero];rw[abs_le];rw[abs_le] at V U
    exact⟨by
     linarith[mlL V.1 (sub_nonneg.mpr Y),mlL U.1 s0],
     by linarith[mlL V.2 (sub_nonneg.mpr Y),mlL U.2 s0]⟩)
   have P:ContMDiff I1 I2 ∞ (qw g∘c):=fun t =>(xu g (n t)).comp t E.contMDiff.contMDiffAt
   have h0:(qw g∘c) 0=qw g p:=cAg _ (qf (by simp[c,f]) (by simp[c,f]))
   have h1:(qw g∘c) 1=qw g q:=cAg _ (qf (by simp[c,f]) (by simp[c,f]))
   refine(h0▸h1▸zv (qI g m) P).trans ?_
   have z:∀ t,√((qI g m).inner (qw g (c t)) (mfderiv I1 I2 (qw g∘c) t (1:ℝ))
    (mfderiv I1 I2 (qw g∘c) t (1:ℝ))) =
    deriv f t*(|q 0-p 0| + |q 1-p 1|):=fun t=>by
    have y:=(qS.differentiable qe t).hasDerivAt
    have Q:HasDerivAt c (e2 (deriv f t*(q 0-p 0)) (deriv f t*(q 1-p 1))) t :=
     vk ((((y.const_sub 1).mul_const _).add (y.mul_const _)).congr_deriv (by ring))
      ((((y.const_sub 1).mul_const _).add (y.mul_const _)).congr_deriv (by ring))
    have O:mfderiv I1 I2 (qw g∘c) t (1:ℝ)=mfderiv I2 I2 (qw g) (c t)
     (e2 (deriv f t*(q 0-p 0)) (deriv f t*(q 1-p 1))) :=
     (dFL (mfderiv_comp t ((xu g (n t)).mdifferentiableAt qe)
      (E.contMDiff.mdifferentiable qe t)) (1:ℝ)).trans
     (cAg (mfderiv I2 I2 (qw g) (c t))
      ((by rw[mfderiv_eq_fderiv];exact(dFL Q.hasFDerivAt.fderiv (1:ℝ)).trans (one_smul ℝ _) :
       mfderiv I1 I2 c t (1:ℝ)=_)))
    have B:0≤deriv f t:=smoothTransition.monotone.deriv_nonneg;rw[O,(vP g m (n t) _).2,wc,w9]
    rcases hc with he | ⟨k,G,F⟩
    · simp[he,sqrt_sq_eq_abs,abs_mul,abs_of_nonneg B]
    · have S:zu m ((1-f t)*p 0+f t*q 0) ((1-f t)*p 1+f t*q 1)=1:=by
       rw[show(1-f t)*p 1+f t*q 1=(k:ℝ)/M by rw[G,F];ring];exact(qO m).2.2.2.2 _ k
      rw[S,G,F];simp[sqrt_sq_eq_abs,abs_mul,abs_of_nonneg B]
   unfold xD curveLength;change (∫ t in 0..1,√((qI g m).inner (qw g (c t)) _ _))≤_
   rw[iCg fun t _=>z t,integral_mul_const,iFt (f:=f)
     (fun t _=>(qS.differentiable qe t).hasDerivAt)
     ((qS.continuous_deriv (by simp)).intervalIntegrable 0 1)];simp[f]
 set l:ℤ:=round ((M:ℝ)*a 1);set h:ℝ:=(l:ℝ)/M;have hyg : |h-a 1|≤1/(2*(M:ℝ)):=by
  rw[show h-a 1=-(((M:ℝ)*a 1-l)/M) by dsimp[h];field_simp[s.ne'];ring,
   abs_neg,abs_div,abs_of_pos s]
  exact(dlR (abs_sub_round _) s.le).trans_eq (by field_simp[s.ne'])
 have d1:=r a (e2 (a 0) h) ha ha (inl rfl)
 have d2:=r (e2 (a 0) h) (e2 (b 0) h) ha hb (inr ⟨l,rfl,rfl⟩)
 have d3:=r (e2 (b 0) h) b hb hb (inl rfl)
 simp only[cons_val_zero,cons_val_one,sub_self,abs_zero,zero_add,add_zero] at d1 d2 d3
 have X:1/(2*(M:ℝ))+(1/M+1/M)+1/(2*M)=3/M:=by field_simp[s.ne'];ring
 linarith[show |b 0-a 0|≤|b 0| + |a 0| by simpa using abs_sub_le (b 0) 0 (a 0),
  show |b 1-h|≤|b 1-a 1| + |h-a 1| by
  simpa[aSC h (a 1)] using abs_sub_le (b 1) (a 1) h,
  zj (qI g m) (qw g a) (qw g (e2 (a 0) h)) (qw g b),
  zj (qI g m) (qw g (e2 (a 0) h)) (qw g (e2 (b 0) h)) (qw g b)]
private lemma vo {X : Type} [TpS X] {a b : X → ℝ} {x : X}
 (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : ∀ᶠ w in 𝓝 x, xV (a w) = xV (b w)) :
 ∃ c:ℤ,a =ᶠ[𝓝 x] fun w=>b w+c:=by
 obtain⟨c,hc⟩:=zb.mp h.self_of_nhds;refine⟨c,?_⟩
 filter_upwards[h,(ha.sub hb).preimage_mem_nhds (bNh _ (by norm_num:(0:ℝ)<1/2))] with w hw hbw
 obtain⟨n,hn⟩:=zb.mp hw;have hd : |(n:ℝ)-c| < 1:=by
  have : |(a w-b w)-(a x-b x)| < 1/2:=by rwa[mem_preimage,mem_ball,rDE] at hbw
  rw[hn,hc] at this;linarith
 have:n=c:=sub_eq_zero.mp (abs_lt_one_iff.mp (by exact_mod_cast hd))
 subst this;linarith
private lemma zs {z : E2} (hz : |z 0| < 3 / 8) : |z 0 - (round (z 0) : ℤ)| < 3 / 8 := by
 rwa[qs (k:=0) (by simp;linarith),Int.cast_zero,sub_zero]
private lemma jy (g : ℕ) {p q : E2} (k : |p 0| < 3 / 8) (f : |q 0| < 3 / 8)
 (he : qw g p = qw g q) : p 0 = q 0 ∧ ∃ b : ℤ, p 1 - q 1 = b := by
 unfold qw at he;rw[dif_pos (zs k),dif_pos (zs f)] at he
 rcases Quotient.exact he with h | ⟨l,_⟩ | ⟨l,_⟩
 · obtain⟨a,b,c⟩:=qh.mp (Prod.mk.inj (cAg Subtype.val h)).2
   have m:p 0-q 0=a:=by simpa[qa] using cAg (· 0) c
   have ha:a=0:=abs_lt_one_iff.mp (by
    have : |(a:ℝ)| < 1:=abs_lt.mpr ⟨by
     linarith[abs_lt.mp k,abs_lt.mp f],
     by linarith[abs_lt.mp k,abs_lt.mp f]⟩
    exact_mod_cast this)
   exact⟨by simp[ha] at m;linarith,b,by simpa[qa] using cAg (· 1) c⟩
 · change 0+1=0 at l;omega
 · change 0+1=0 at l;omega
private lemma wu (g : ℕ) {γ : ℝ → qy g} (af : ContMDiff I1 I2 ∞ γ)
 {M t2 : ℝ} (ht : M ≤ t2) {u v : E2} (hu : |u 0| ≤ 1 / 8) (hv : |v 0| ≤ 1 / 8)
 (ae : γ M = qw g u) (ad : γ t2 = qw g v) :
 ∃ b:ℤ,|(v 1+(b:ℝ))-u 1| ≤ ∫ t in M..t2,√((q1 g).inner (γ t)
  (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ))):=by
 let n:ℝ→ℝ:=fun t=>√((q1 g).inner (γ t)
  (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ)))
 have N:Continuous n:=qz (q1 g) af
 have aq:∀ t,xz g (γ t)<3/8→∃ X Y:ℝ→ℝ,ContDiffAt ℝ ∞ X t∧ContDiffAt ℝ ∞ Y t ∧
  |deriv X t|≤n t∧|deriv Y t|≤n t ∧
  ∀ᶠ s in 𝓝 t,γ s=qw g (e2 (X s) (Y s))∧|X s| < 3/8:=fun t O=>by
  obtain⟨a,ha⟩:=qRp (γ t);rw[←ha] at O
  have a7:a.1.1=⟨0,nMR g 1⟩:=Fin.ext (by
   by_contra h;change (if a.1.1.1=0 then _ else (3/8:ℝ))<3/8 at O;simp[h] at O)
  obtain⟨x,hx⟩:=qRp a.1.2;have a2 : |x 0-(round (x 0):ℤ)| < 3/8:=by
   change (if a.1.1.1=0 then _ else _)<3/8 at O
   rw[if_pos (cAg Fin.val a7),←hx] at O;exact(min_lt_iff.mp O).resolve_left (lt_irrefl _)
  let z:E2:=e2 (x 0-(round (x 0):ℤ)) (x 1);obtain⟨δ,av,aw,aC,aG⟩:=kZ g (zs (z:=z) a2)
  set S:=min δ (3/8-|z 0|);have aa:0<S:=lt_min av (by change |z 0| < 3/8 at a2;linarith)
  let e:=qq g ⟨0,nMR g 1⟩ z S ((min_le_left _ _).trans aw)
   fun y hy=>aC y (bSB (min_le_left _ _) hy)
  have he:e∈atlas E2 (qy g):=⟨_,_,_,_,_,rfl⟩
  have ap:∀ y∈ball z S,|y 0| < 3/8∧qw g y=e.symm y:=fun y hy=>by
   have hd:=(qg (y-z) 0).trans_lt ((by simpa[dEq] using hy:‖y-z‖ < S).trans_le (min_le_right _ _))
   exact⟨by
    have hz:|z 0|<3/8:=a2;rw[pSA] at hd
    have h0:=abs_add_le (y 0-z 0) (z 0);rw[sub_add_cancel] at h0;linarith,by
    rw[qX hy];unfold qw;rw[dif_pos (aG y (bSB (min_le_left _ _) hy)).1]⟩
  have ay:e.symm z=γ t:=by
   rw[←ha,qX (mBS aa)];congr 1;exact sEx
    (pEx a7.symm ((qh.mpr ⟨-round (x 0),0,qf (by simp[z,qa]) (by simp[z,qa])⟩).trans hx))
  have E:γ t∈e.source:=ay▸e.map_target (qi.symm▸mBS aa)
  have ag:ContMDiffAt I1 I2 ∞ (e∘γ) t :=(cMx (sMA he) E).comp t af.contMDiffAt
  have a1:e (γ t)∈ball z S:=qi▸e.map_source E;set w:E2:=deriv (e∘γ) t
  have ao:=mfderiv_comp t ((cSM (sMA he)
   (e.map_source E)).mdifferentiableAt qe) (ag.mdifferentiableAt qe)
  have G:e.symm∘(e∘γ) =ᶠ[𝓝 t] γ :=
   evM ((e.open_source.preimage af.continuous).mem_nhds E) fun _ hs=>e.left_inv hs
  have aE:mfderiv I1 I2 (e∘γ) t (1:ℝ)=w:=by
   rw[mfderiv_eq_fderiv]
   exact(dFL (ag.contDiffAt.differentiableAt qe).hasDerivAt.hasFDerivAt.fderiv (1:ℝ)).trans
    (one_smul ℝ w)
  have ax:(mfderiv I2 I2 e.symm (e (γ t)) w:E2)=(mfderiv I1 I2 γ t (1:ℝ):E2):=by
   rw[←aE];exact(cAg (fun T=>(T (1:ℝ):E2)) (G.mfderiv_eq.symm.trans ao)).symm
  have az:n t=√(w 0^2+w 1^2):=by
   dsimp only[n];congr 1
   have aH:∀(q:qy g) (hq:e.symm (e (γ t))=q) (ac:TSp I2 (e.symm (e (γ t)))) (ab:TSp I2 q),
    (ac:E2)=ab→(q1 g).inner _ ac ac=(q1 g).inner q ab ab:=by
    rintro _ rfl _ _ hv;exact cAg (fun r=>(q1 g).inner _ r r) hv
   refine(aH _ (e.left_inv E) _ _ ax).symm.trans ?_
   unfold q1;simpa[(kr g (zs (ap _ a1).1)).2,sq] using
    vf g (k:=⟨0,nMR g 1⟩) cd0 (fun _=>z1p) (fun _ _ _=>rfl) (fun _ _=>rfl) a1 w w
  have a5:∀ i:Fin 2,|deriv (fun s=>(e (γ s)) i) t|≤n t:=fun i=>by
   change |deriv ((proj i:E2 →L[ℝ] ℝ)∘(e∘γ)) t|≤n t
   rw[((proj i:E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (ag.contDiffAt.differentiableAt qe).hasDerivAt).deriv,az]
   change |w i|≤√(w 0^2+w 1^2);rw[←sqrt_sq_eq_abs]
   exact srL (by fin_cases i<;>dsimp<;>linarith[sqN (w 0),sqN (w 1)])
  refine⟨fun s=>(e (γ s)) 0,fun s=>(e (γ s)) 1,(qc 0).contDiffAt.comp t ag.contDiffAt,
   (qc 1).contDiffAt.comp t ag.contDiffAt,a5 0,a5 1,?_⟩
  filter_upwards[(e.open_source.preimage af.continuous).mem_nhds E] with s hs
  have B:e (γ s)∈ball z S:=qi▸e.map_source hs
  exact⟨by
   rw[show e2 ((e (γ s)) 0) ((e (γ s)) 1)=e (γ s) from qf rfl rfl,
   (ap _ B).2,e.left_inv hs],(ap _ B).1⟩
 have ah:Continuous (fun s=>xz g (γ s)):=(xz g).continuous.comp af.continuous
 have l:∀ w:E2,|w 0| < 3/8→xz g (qw g w)=|w 0|:=fun w hw=>by
  have h0:round (w 0)=0:=qs (k:=0) (by simp;linarith);unfold qw;rw[dif_pos (zs hw)]
  change (if (0:ℕ)=0 then min (3/8:ℝ) |w 0-(round (w 0):ℤ)| else 3/8)=|w 0|
  simp[h0,min_eq_right hw.le]
 have an:∀{a b} {f:ℝ→ℝ},a≤b→ContinuousOn f (Icc a b) →
  (∀ t∈Ioo a b,ContDiffAt ℝ ∞ f t∧|deriv f t|≤n t)→|f b-f a|≤∫ t in a..b,n t :=
  fun {a b f} V hfc hfd=>by
   have aF:ContinuousOn (deriv f) (Ioo a b):=fun t h =>((cAp ℝ ℝ (1:ℝ)).continuous.continuousAt.comp
     (((hfd t h).1.of_le (by simp:(1:WithTop ℕ∞)≤∞)).continuousAt_fderiv
      one_ne_zero)).continuousWithinAt
   have a4:MeasureTheory.IntegrableOn (deriv f) (Ioo a b) volume :=
    (N.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono' (aF.aestronglyMeasurable mIo)
     (ae_restrict_of_forall_mem mIo fun t h=>(norm_eq_abs _).symm▸(hfd t h).2)
   rw[←iFL V hfc (fun t h=>((hfd t h).1.differentiableAt qe).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le V).mpr a4),
    iLe V,iLe V,
    iIo,iIo]
   exact(MeasureTheory.norm_integral_le_integral_norm _).trans (setIntegral_mono_on a4.norm
    (N.integrableOn_Icc.mono_set Ioo_subset_Icc_self) mIo
    fun t h=>(norm_eq_abs _).symm▸(hfd t h).2)
 by_cases hall:∀ t∈Icc M t2,xz g (γ t)<3/8
 · rcases eq_or_lt_of_le ht with rfl | O
   · obtain⟨b,hb⟩:=(jy g (by linarith) (by linarith) (ae.symm.trans ad)).2
     exact⟨b,by simp[show v 1+(b:ℝ)-u 1=0 by linarith]⟩
   classical
   let Q:qy g→vE:=fun p =>if h:∃ z:E2,|z 0| < 3/8∧qw g z=p then xV (h.choose 1) else 0
   have aj:∀ z:E2,|z 0| < 3/8→Q (qw g z)=xV (z 1):=fun z hz=>by
    have hx:∃ w:E2,|w 0| < 3/8∧qw g w=qw g z:=⟨z,hz,rfl⟩
    dsimp only[Q];rw[dif_pos hx];exact zb.mpr (jy g hx.choose_spec.1 hz hx.choose_spec.2).2
   have ar:0<t2-M:=sub_pos.mpr O
   obtain⟨L,aK,a0,_⟩:=zw (α:=fun τ=>Q (γ (M + τ * (t2-M)))) fun τ hτ=>by
    obtain⟨_,Y,_,ak,_,_,G⟩:=aq (M+τ*(t2-M)) (hall _ ⟨by nlinarith[hτ.1],by nlinarith[hτ.2]⟩)
    exact(cAt (f:=fun s=>M+s*(t2-M)) ((v9.continuousAt.comp ak.continuousAt).congr
     (G.mono fun s ⟨h1,h2⟩=>(h1▸aj (e2 _ _) h2).symm))
     (ca0.add (continuousAt_id.mul ca0))).continuousWithinAt
   let F:ℝ→ℝ:=fun t=>L ((t-M)/(t2-M));have hτm:∀ t∈Icc M t2,(t-M)/(t2-M)∈Icc (0:ℝ) 1:=fun t h =>
    ⟨dvN (by linarith[h.1]) ar.le,(div_le_one ar).mpr (by linarith[h.2])⟩
   have a8:ContinuousOn F (Icc M t2):=aK.comp (by fun_prop) hτm
   have au:∀ t∈Icc M t2,xV (F t)=Q (γ t):=fun t h=>by
    simpa[F,div_mul_cancel₀ _ ar.ne'] using a0 _ (hτm t h)
   have hbd:=an ht a8 fun t U=>by
    obtain⟨_,Y,_,ak,_,hYb,G⟩:=aq t (hall t ⟨U.1.le,U.2.le⟩)
    obtain⟨c,hc⟩:=vo (a8.continuousAt (Icc_mem_nhds U.1 U.2)) ak.continuousAt (by
      filter_upwards[Ioo_mem_nhds U.1 U.2,G] with s hs ⟨h1,h2⟩
      rw[au s ⟨hs.1.le,hs.2.le⟩,h1,aj (e2 _ _) h2];simp)
    exact⟨(ak.add contDiffAt_const).congr_of_eventuallyEq hc,by rwa[hc.deriv_eq,deriv_add_const]⟩
   obtain⟨b1,aA⟩:=zb.mp ((au M ⟨le_rfl,ht⟩).trans (ae▸aj u (by linarith)))
   obtain⟨b2,a9⟩:=zb.mp ((au t2 ⟨ht,le_rfl⟩).trans (ad▸aj v (by linarith)))
   exact⟨b2-b1,(show |(v 1+((b2-b1:ℤ):ℝ))-u 1|=|F t2-F M| by congr 1;push_cast;linarith)▸hbd⟩
 · obtain⟨ts,a3,P⟩:∃ ts∈Icc M t2,3/8≤xz g (γ ts):=by
    by_contra h;exact hall fun t B=>lt_of_not_ge fun hg=>h ⟨t,B,hg⟩
   have a6:∀{p q},p≤q→(xz g (γ p)≤1/8∧3/8≤xz g (γ q) ∨
    3/8≤xz g (γ p)∧xz g (γ q)≤1/8)→1/4≤∫ t in p..q,n t :=
    fun {p q} hpq hend=>by
     obtain⟨a,b,aB,V,aI,hd,am⟩:∃ a b,p≤a∧a<b∧b≤q ∧1/4≤|xz g (γ b)-xz g (γ a)| ∧
      ∀ t∈Ioo a b,0<xz g (γ t)∧xz g (γ t)<3/8:=by
      rcases hend with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · have hb:=(cIc.inter (isClosed_le cc0 ah)).csInf_mem
         ⟨q,⟨hpq,le_rfl⟩,hq⟩ ⟨p,fun _ h=>h.1.1⟩
        have ha:=(cIc.inter (isClosed_le ah cc0)).csSup_mem
         ⟨p,⟨le_rfl,hb.1.1⟩,hp⟩ ⟨_,fun _ h=>h.1.2⟩
        have ha2:xz g (γ _)≤1/8:=ha.2;have hb2:3/8≤xz g (γ _):=hb.2
        refine⟨_,_,ha.1.1,lLN ha.1.2 fun h=>by rw[h] at ha2;linarith,hb.1.2,
         (by linarith:1/4≤xz g (γ _)-xz g (γ _)).trans (le_abs_self _),fun t B =>
         ⟨lt_trans (by norm_num) (lt_of_not_ge fun h=>B.1.not_ge
          (le_csSup ⟨_,fun _ x=>x.1.2⟩ ⟨⟨ha.1.1.trans B.1.le,B.2.le⟩,h⟩)),
          lt_of_not_ge fun h=>B.2.not_ge (csInf_le ⟨p,fun _ x=>x.1.1⟩
           ⟨⟨ha.1.1.trans B.1.le,B.2.le.trans hb.1.2⟩,h⟩)⟩⟩
      · have ha:=(cIc.inter (isClosed_le cc0 ah)).csSup_mem
         ⟨p,⟨le_rfl,hpq⟩,hp⟩ ⟨q,fun _ h=>h.1.2⟩
        have hb:=(cIc.inter (isClosed_le ah cc0)).csInf_mem
         ⟨q,⟨ha.1.2,le_rfl⟩,hq⟩ ⟨_,fun _ h=>h.1.1⟩
        have ha2:3/8≤xz g (γ _):=ha.2;have hb2:xz g (γ _)≤1/8:=hb.2
        refine⟨_,_,ha.1.1,lLN hb.1.1 fun h=>by rw[h] at ha2;linarith,hb.1.2,
         (by linarith:1/4≤-(xz g (γ _)-xz g (γ _))).trans (neg_le_abs _),fun t B =>
         ⟨lt_trans (by norm_num) (lt_of_not_ge fun h=>B.2.not_ge
          (csInf_le ⟨_,fun _ x=>x.1.1⟩ ⟨⟨B.1.le,B.2.le.trans hb.1.2⟩,h⟩)),
          lt_of_not_ge fun h=>B.1.not_ge (le_csSup ⟨q,fun _ x=>x.1.2⟩
           ⟨⟨ha.1.1.trans B.1.le,B.2.le.trans hb.1.2⟩,h⟩)⟩⟩
     have h1:1/4≤∫ t in a..b,n t:=hd.trans (an V.le ah.continuousOn fun t B=>by
      obtain⟨X,_,al,_,aJ,_,G⟩:=aq t (am t B).2;have aD:X t≠0:=fun h0=>by
       obtain⟨e1,ai⟩:=G.self_of_nhds
       linarith[(am t B).1,show xz g (γ t)=0 by rw[e1,l (e2 _ _) ai];simp[h0]]
      let sg:ℝ:=if 0<X t then 1 else -1;have heq:(fun s=>xz g (γ s)) =ᶠ[𝓝 t] fun s=>sg*X s:=by
       rcases lt_or_gt_of_ne aD with hn | hp
       · filter_upwards[G,al.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn)] with s ⟨e1,ai⟩ hs
         simp[sg,hn.not_gt,e1,l (e2 _ _) ai,abs_of_neg (show X s<0 from hs)]
       · filter_upwards[G,al.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)] with s ⟨e1,ai⟩ hs
         simp[sg,hp,e1,l (e2 _ _) ai,abs_of_pos (show 0<X s from hs)]
      exact⟨(contDiffAt_const.mul al).congr_of_eventuallyEq heq,by
       rw[heq.deriv_eq,deriv_const_mul _ (al.differentiableAt qe),abs_mul,
        show |sg|=1 by dsimp[sg];split_ifs<;>norm_num,one_mul];exact aJ⟩)
     rw[←iAj (N.intervalIntegrable p a) (N.intervalIntegrable a q),←iAj
      (N.intervalIntegrable a b) (N.intervalIntegrable b q)]
     have h0:∀ t,0≤n t:=fun _=>srN _
     linarith[iNn (μ:=volume) aB fun t _=>h0 t,iNn (μ:=volume) aI fun t _=>h0 t]
   have hL:=a6 a3.1 (inl ⟨by rw[ae,l u (by linarith)];exact hu,P⟩)
   have hR:=a6 a3.2 (inr ⟨P,by rw[ad,l v (by linarith)];exact hv⟩)
   rw[←iAj (N.intervalIntegrable M ts) (N.intervalIntegrable ts t2)]
   exact⟨-round (v 1-u 1),by
    simpa[sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using
     (abs_sub_round (v 1-u 1)).trans (by linarith)⟩
private lemma k9 (g m : ℕ) (p q : qy g) : ql (q1 g) p q≤ql (qI g m) p q ∧
  ql (qI g m) p q≤ql (q1 g) p q+4/((m+8:ℕ):ℝ):=by
 set M:=m+8;have O:(0:ℝ)<M:=by positivity
 have P:1/(M:ℝ)≤1/8 :=one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 8≤M by omega))
 refine⟨le_csInf (xM (qI g m) p q) fun _ ⟨γ,f,Q,h1,hL⟩ =>
  hL▸(Q▸h1▸zv (q1 g) f).trans (iMo z01 ((qz (q1 g) f).intervalIntegrable 0 1)
   ((qz (qI g m) f).intervalIntegrable 0 1)
   fun t _=>srL (kS g m (γ t) _).1),?_⟩
 obtain⟨_,⟨γ,f,Q,h1,rfl⟩,hL⟩:=eLC (xM (q1 g) p q) (lt_add_of_pos_right _ (one_div_pos.mpr O))
 let F:ℝ→ℝ:=fun t=>√((q1 g).inner (γ t)
  (mfderiv I1 I2 γ t (1:ℝ)) (mfderiv I1 I2 γ t (1:ℝ)))
 have s:Continuous F:=qz _ f;have r:∀{a b},a≤b→(∀ t∈Ioo a b,1/(M:ℝ)<xz g (γ t)) →
  ql (qI g m) (γ a) (γ b)≤∫ t in a..b,F t:=fun {a b} hab hout =>
  (wo (qI g m) f hab).trans_eq (by
   rw[iLe hab,iLe hab,iIo,iIo]
   exact sIC mIo fun t n =>cAg sqrt ((kS g m (γ t) _).2 (hout t n)))
 let S:Set ℝ:={t∈Icc 0 1 | xz g (γ t)≤1/(M:ℝ)}
 by_cases hSn:S.Nonempty
 · have N:IsClosed S:=cIc.inter (isClosed_le ((xz g).continuous.comp f.continuous) cc0)
   have k:sInf S∈S:=N.csInf_mem hSn ⟨0,fun _ h=>h.1.1⟩
   have c:sSup S∈S:=N.csSup_mem hSn ⟨1,fun _ h=>h.1.2⟩
   have E:∀ t∈S,∃ u:E2,|u 0|≤1/(M:ℝ)∧γ t=qw g u:=fun t ⟨_,l⟩=>by
    obtain⟨a,ha⟩:=qRp (γ t);rw[←ha] at l ⊢
    have G:a.1.1=⟨0,nMR g 1⟩:=Fin.ext (by
     by_contra h;change (if a.1.1.1=0 then _ else (3/8:ℝ))≤_ at l;rw[if_neg h] at l;linarith)
    obtain⟨x,hx⟩:=qRp a.1.2;have X:xz g (vW a)=min (3/8) |x 0-(round (x 0):ℤ)|:=by
     change (if a.1.1.1=0 then _ else _)=_;rw[if_pos (cAg Fin.val G),←hx];rfl
    change xz g (vW a)≤1/M at l;rw[X] at l
    have U : |x 0-(round (x 0):ℤ)|≤1/(M:ℝ):=(min_le_iff.mp l).resolve_left (by linarith)
    refine⟨e2 (x 0-(round (x 0):ℤ)) (x 1),U,?_⟩
    unfold qw;rw[dif_pos (zs (z:=e2 _ _) (by change |x 0-_| < _;linarith))]
    exact cAg vW (sEx (pEx G (hx.symm.trans
     (qh.mpr ⟨round (x 0),0,qf (by simp[qa]) (by simp[qa])⟩))))
   obtain⟨u,hu,B⟩:=E _ k;obtain⟨v,hv,y⟩:=E _ c
   obtain⟨b,hb⟩:=wu g f (csInf_le ⟨0,fun _ h=>h.1.1⟩ c) (hu.trans P) (hv.trans P) B y
   have V:γ (sSup S)=qw g (e2 (v 0) (v 1+b)):=by
    rw[y];unfold qw
    rw[dif_pos (zs (by linarith)),dif_pos (zs (z:=e2 _ _) (by change |v 0| < _;linarith))]
    exact cAg vW (sEx (pEx rfl (qh.mpr ⟨0,-b,qf (by simp[qa]) (by simp[qa])⟩)))
   have Y:ql (qI g m) (γ (sInf S)) (γ (sSup S))≤(∫ t in sInf S..sSup S,F t)+3/M:=by
    rw[B,V];exact(wp g m hu (show |(e2 (v 0) (v 1+b)) 0|≤1/M from hv)).trans
     (by simp only[cons_val_one,cons_val_zero];linarith)
   have d1:=Q▸r k.1.1 fun t n=>lt_of_not_ge fun h =>
    n.2.not_ge (csInf_le ⟨0,fun _ h=>h.1.1⟩ ⟨⟨n.1.le,n.2.le.trans k.1.2⟩,h⟩)
   have d3:=h1▸r c.1.2 fun t n=>lt_of_not_ge fun h =>
    n.1.not_ge (le_csSup ⟨1,fun _ h=>h.1.2⟩ ⟨⟨c.1.1.trans n.1.le,n.2.le⟩,h⟩)
   have hsp:(∫ t in (0:ℝ)..sInf S,F t)+(∫ t in sInf S..sSup S,F t) +
    (∫ t in sSup S..1,F t)=xD (q1 g) γ:=by
    rw[add_assoc,iAj (s.intervalIntegrable _ _) (s.intervalIntegrable _ _),iAj
     (s.intervalIntegrable _ _) (s.intervalIntegrable _ _)];rfl
   change xD (q1 g) γ<ql (q1 g) p q+1/M at hL;have:3/(M:ℝ)+1/M=4/M:=by ring
   linarith[zj (qI g m) p (γ (sInf S)) q,zj (qI g m) (γ (sInf S)) (γ (sSup S)) q]
 · have d:=Q▸h1▸r z01 fun t n=>lt_of_not_ge fun h=>hSn ⟨t,⟨n.1.le,n.2.le⟩,h⟩
   change xD (q1 g) γ<ql (q1 g) p q+1/M at hL
   have:1/(M:ℝ)≤4/M:=(div_le_div_iff_of_pos_right O).mpr (by norm_num)
   linarith[show(∫ t in 0..1,F t)=xD (q1 g) γ from rfl]
private lemma jM (m : ℕ) {x : ℝ} (B : |x| ≤ 1 / (2 * ((m + 8 : ℕ) : ℝ))) :
 (∫ y in 0..1,(zu m x y)⁻¹)≤2/((m+8:ℕ):ℝ)^3:=by
 set M:=m+8;have a:(0:ℝ)<M:=by positivity
 have c:3≤M^4:=le_trans (by norm_num:3≤8^4) (pow_le_pow_left (by omega) 4);have f:qo M x=1:=by
  have p : |x| < 1/2:=B.trans_lt (by
   rw[one_div_lt_one_div (by positivity) (by norm_num)];linarith[show(8:ℝ)≤M by exact_mod_cast
    (Nat.le_add_left 8 m)])
  have l:round x=0:=qs (by simpa using p)
  exact kt (by
   rw[l,Int.cast_zero,sub_zero,abs_mul,abs_of_pos a]
   exact(mlL B a.le).trans_eq (by field_simp[a.ne']))
 let b:ℝ→ℝ:=fun y=>qo (M^4) ((M:ℝ)*y);have g:Continuous b:=(qK c).continuous.comp (cc0.mul ci0)
 have n:∀ y,(zu m x y)⁻¹≤1/(M:ℝ)^3+b y:=fun y=>by
  obtain⟨s,h⟩:=zJ (M^4) ((M:ℝ)*y)
  have E:zu m x y=1+(M:ℝ)^3*(1-b y):=by change 1+(M:ℝ)^3*qo M x*(1-b y)=_;rw[f,mul_one]
  have z:0<zu m x y:=by rw[E];linarith[mlN (pow_nonneg a.le 3) (sub_nonneg.mpr h)]
  rw[inv_le_iff_one_le_mul₀ z,E]
  have h1:0≤(M:ℝ)^3*(1-b y)*b y :=mlN (mlN (by positivity) (sub_nonneg.mpr h)) s
  have h2:(M:ℝ)^3*(1/(M:ℝ)^3)=1:=mul_one_div_cancel (by positivity)
  have h3:(0:ℝ)≤1/(M:ℝ)^3:=by positivity
  linarith[show(1/(M:ℝ)^3+b y)*(1+(M:ℝ)^3*(1-b y))=1+1/(M:ℝ)^3+(M:ℝ)^3*(1-b y)*b y by
   calc (1/(M:ℝ)^3+b y)*(1+(M:ℝ)^3*(1-b y))
   =1/(M:ℝ)^3+b y+(1-b y)*((M:ℝ)^3*(1/(M:ℝ)^3)) +
     (M:ℝ)^3*(1-b y)*b y:=by ring
    _=_:=by rw[h2];ring]
 have r:(∫ y in 0..1,b y)=zK/((M^4:ℕ):ℝ) :=(zG (qK c).continuous (q8 _)
   (k:=(M:ℤ)) (by exact_mod_cast (show M≠0 by omega))).trans (vi c)
 have q:Continuous (fun y=>(zu m x y)⁻¹) :=(((qO m).1.continuous.comp (q3 cc0 ci0)).inv₀
   fun y=>(lLe z1p ((qO m).2.1 x y)).ne')
 refine(iMo z01 (q.intervalIntegrable 0 1)
  (iIc.add (g.intervalIntegrable 0 1)) fun y _=>n y).trans ?_
 rw[integral_add iIc (g.intervalIntegrable 0 1),
  integral_const,sub_zero,smul_eq_mul,one_mul,r,cast_pow]
 have hk:zK/(M:ℝ)^4≤1/(M:ℝ)^3:=by
  rw[div_le_div_iff₀ (by positivity) (by positivity)]
  have:zK≤(M:ℝ):=xj.2.trans
   (le_trans (by norm_num:(2:ℝ)≤8) (by exact_mod_cast (Nat.le_add_left 8 m)))
  calc zK*(M:ℝ)^3≤(M:ℝ)*(M:ℝ)^3:=by gcongr
   _=1*(M:ℝ)^4:=by ring
 linarith[show(1:ℝ)/(M:ℝ)^3+1/(M:ℝ)^3=2/(M:ℝ)^3 by ring]
private lemma wW (L : E2 →L[ℝ] E2) :
 let a:(Fin 2 → ℝ) ≃L[ℝ] E2:=(EuclideanSpace.equiv (Fin 2) ℝ).symm
 ((a.symm.toContinuousLinearMap.comp L).comp a.toContinuousLinearMap).det=L.det:=by
 intro a;let b:=basisFun (Fin 2) ℝ
 change ((a.symm.toContinuousLinearMap.comp L).comp a.toContinuousLinearMap).toLinearMap.det =
  L.toLinearMap.det
 rw[←det_toMatrix (Pi.basisFun ℝ (Fin 2)),
  ←det_toMatrix (OrthonormalBasis.toBasis b)]
 congr 1
private lemma wW2 (A : E2 →L[ℝ] E2) :
 A.det = A (e2 1 0) 0 * A (e2 0 1) 1 - A (e2 1 0) 1 * A (e2 0 1) 0 := by
 let k:(Fin 2 → ℝ) ≃L[ℝ] E2:=(EuclideanSpace.equiv (Fin 2) ℝ).symm
 let bP:=Pi.basisFun ℝ (Fin 2);rw[←wW A]
 let M:=LinearMap.toMatrix bP bP
  ((k.symm.toContinuousLinearMap.comp A).comp k.toContinuousLinearMap).toLinearMap
 change LinearMap.det _=_;rw[←det_toMatrix bP];change M.det=_;rw[det_fin_two]
 have hm:∀ i j,M i j=A (k (bP j)) i:=fun i j=>by simp[M,bP];rfl
 rw[hm,hm,hm,hm,show k (bP 0)=e2 1 0 from qf (by simp[k,bP]) (by simp[k,bP]),
  show k (bP 1)=e2 0 1 from qf (by simp[k,bP]) (by simp[k,bP])];ring
private lemma wQ0 (g : ℕ) (φ : Dif I2 I2 (qy g) (qy g) ∞) : ∃ j : Fin (max g 1) × Fin 2,
 jN ((xn g j.1 j.2).comp ((⟨φ, φ.continuous⟩ : C(qy g, qy g)).comp
  (xd g ⟨0, nMR g 1⟩ 1))) ≠ 0 := by
 let k0:Fin (max g 1):=⟨0,nMR g 1⟩
 by_contra aP
 obtain⟨q,hq⟩:=jT g (Pi.single (k0,(1:Fin 2)) 1);obtain⟨f',rfl⟩:=qRp q
 let c:=kD g (va φ.toHomeomorph.symm (qMk f'))
 have hc:va φ.toHomeomorph.symm (qMk f') =∑ j,c j•qMk (xn g j.1 j.2):=j9 g (by
  rw[map_sum];refine funext fun i=>by
   rw[Finset.sum_apply]
   simp only[map_zsmul,kD,AddMonoidHom.coe_mk,ZeroHom.coe_mk,lift_mk,
   Pi.smul_apply,zsmul_eq_mul,jb,mul_ite,mul_one,mul_zero,
   sum_ite_eq',Finset.mem_univ,ite_true];rfl)
 have bm:(qMk f':jg (qy g))=qMk (∑ j,c j•(xn g j.1 j.2).comp
  (⟨φ,φ.continuous⟩:C(qy g,qy g))):=by
  have:=cAg (va φ.toHomeomorph) hc
  have hl:va φ.toHomeomorph (va φ.toHomeomorph.symm (qMk f')) =
   qMk f':=cAg qMk (by ext p;simp)
  rw[hl,map_sum] at this;exact this.trans (by
   simp only[map_zsmul]
   exact(map_sum (mk' (nHS (qy g))) _ _).symm)
 obtain⟨G,hG⟩:=qEq.mp bm
 have h0:jN ((-f'+∑ j,c j•(xn g j.1 j.2).comp
  (⟨φ,φ.continuous⟩:C(qy g,qy g))).comp (xd g k0 1))=0:=by
  rw[←Int.cast_inj (α:=ℝ),kx,Int.cast_zero]
  exact(zZ ((G.comp (xd g k0 1)).continuous.comp v9).continuousOn fun _ _=>hG _).trans
   (by dsimp only[comp_apply]
       rw[show xV (1:ℝ)=0 from AddCircle.coe_period (1:ℝ)];exact sub_self _)
 have bt:(-f'+∑ j,c j•(xn g j.1 j.2).comp (⟨φ,φ.continuous⟩:C(qy g,qy g))).comp
  (xd g k0 1)=-(f'.comp (xd g k0 1))+∑ j,c j•((xn g j.1 j.2).comp
  ((⟨φ,φ.continuous⟩:C(qy g,qy g)).comp (xd g k0 1))):=by ext t;simp[Finset.sum_apply]
 rw[bt,map_add,map_neg,map_sum,sum_eq_zero fun j _=>by
  rw[map_zsmul,zsmul_eq_mul,not_not.mp fun h=>aP ⟨j,h⟩,mul_zero],add_zero,neg_eq_zero] at h0
 exact one_ne_zero ((by
  simpa[kD] using cFn hq (k0,1) :
  jN (f'.comp (xd g k0 1))=1).symm.trans h0)
private lemma wQ1 {c Fz K_ Cs v : ℝ} (A : E2 →L[ℝ] E2) (hc : 0 < c) (an : 0 < Fz) (ac : 0 ≤ Cs)
 (a8 : let u := A (e2 0 1); let w := A (Fz⁻¹ • e2 1 0)
  let r := fun a b : E2 => c * (a 0 * b 0 + a 1 * b 1)
  r u u ≤ K_ * √(r u u * r w w - r u w ^ 2))
 (aJ : v ^ 2 ≤ Cs * ‖A (e2 0 1)‖ ^ 2) : Fz * v ^ 2 ≤ K_ * Cs * |A.det| := by
 dsimp only at a8;have aP:0≤c*Fz⁻¹*|A.det|:=mlN (mlN hc.le (inv_nonneg.mpr an.le)) (aNn _)
 let u:=A (e2 0 1);let w:=A (Fz⁻¹•e2 1 0)
 have hE:c*(u 0*u 0+u 1*u 1)*(c*(w 0*w 0+w 1*w 1))-(c*(u 0*w 0+u 1*w 1))^2=(c*Fz⁻¹*|A.det|)^2:=by
  rw[mul_pow,mul_pow,sq_abs,wW2 A];simp only[u,w,map_smul,pMA,smul_eq_mul];ring
 rw[hE,sqrt_sq aP] at a8
 have hb:‖u‖^2≤K_*Fz⁻¹*|A.det|:=by rw[qJ];exact le_of_mul_le_mul_left (by rw[sq,sq];linarith) hc
 have b4:Fz*‖u‖^2≤K_*|A.det|:=(mlL hb an.le).trans_eq (by field_simp[an.ne'])
 exact(mlL aJ an.le).trans (by rw[mul_left_comm];exact(mlL b4 ac).trans_eq (by ring))
private lemma wQ {g : ℕ} (_hg : 1 ≤ g) : (∀ m p q,ql (q1 g) p q≤ql (qI g m) p q ∧
  ql (qI g m) p q≤ql (q1 g) p q+4/((m+8:ℕ):ℝ)) ∧
 TendstoUniformly (fun m (pq:qy g×qy g)=>ql (qI g m) pq.1 pq.2)
  (fun pq=>ql (q1 g) pq.1 pq.2) atTop ∧
 (∀ h:qB (qy g),Tendsto (fun m=>zr (jd g) (qI g m) h) atTop atTop ∧
  Tendsto (fun m=>ze (jd g) (qI g m) h) atTop atTop):=by
 refine⟨k9 g,zV 8 (fun m pq=>k9 g m pq.1 pq.2),?_⟩
 let k:(Fin 2→ℝ) ≃L[ℝ] E2:=(EuclideanSpace.equiv (Fin 2) ℝ).symm;obtain⟨a4,_,s1,_⟩:=x8
 obtain⟨tm,_,bg⟩:=iCp.exists_isMaxOn ⟨(0:ℝ),le_rfl,z01⟩
  (((a4.of_le (by simp):ContDiff ℝ 1 zp).continuous_deriv le_rfl).pow 2).continuousOn
 set Cs:ℝ:=max 1 (deriv zp tm^2);have ac:0≤Cs:=le_trans z01 (le_max_left _ _)
 have b3:∀ t,deriv zp t^2≤Cs:=fun t=>by
  have he:deriv zp ((t-floor t)+(floor t:ℝ))=deriv zp (t-floor t):=by
   have hf:(fun u=>zp (u+(floor t:ℝ)))=fun u=>zp u+floor t :=funext fun u=>s1 u _
   simpa[deriv_comp_add_const] using cAg (fun f=>deriv f (t-floor t)) hf
  rw[sub_add_cancel] at he;rw[he]
  exact(bg (show t-floor t∈Icc 0 1 from⟨sub_nonneg.mpr (floor_le t),
   (sub_lt_iff_lt_add'.mpr (lt_floor_add_one t)).le⟩)).trans (le_max_right _ _)
 choose kq xq aR ay aL ai az using kT g
 let eq:∀ q,OPH (qy g) E2:=fun q=>qq g (kq q) (xq q) (aR q) (ay q) (aL q)
 let Vq:qy g→Set E2:=fun q=>ball (xq q) (aR q/2);let Uq:qy g→Set (qy g):=fun q=>(eq q).symm '' Vq q
 have af:∀ q,Vq q⊆(eq q).target:=fun q _ hy =>qi.symm▸bSB (half_le_self (ai q).le) hy
 have aD:∀ q {p},p∈Uq q→Uq q∈𝓝 p:=fun q {p} ⟨u,hu,hp⟩=>by
  have hs:p∈(eq q).source:=hp▸(eq q).map_target (af q hu)
  filter_upwards[(eq q).open_source.mem_nhds hs,((eq q).continuousAt hs).preimage_mem_nhds
   ((show eq q p=u from hp▸(eq q).right_inv (af q hu))▸iOB.mem_nhds hu)]
   with r h1 h2 using⟨eq q r,h2,(eq q).left_inv h1⟩
 obtain⟨F,_,aa⟩:=isCompact_univ.elim_nhds_subcover Uq
  fun q _=>aD q ⟨xq q,mBS (half_pos (ai q)),az q⟩
 set Vtot:ENNReal:=∑ q∈F,volume (k ⁻¹' Vq q);have aq:Vtot<⊤:=sum_lt_top.mpr fun q _ =>
  ((isBounded_ball (x:=k.symm (xq q)) (r:=aR q/2)).subset fun u (hu:k u∈Vq q)=>mem_ball.mpr (by
   rw[dEq];refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (nNg (k u-xq q))).mpr
    fun i=>qg (k u-xq q) i) (mem_ball.mp hu))).measure_lt_top
 set D:ℝ:=2*Cs*(Vtot.toReal+1)
 have bc:0<D:=mul_pos (mul_pos two_pos (lLe z1p (le_max_left _ _))) (by positivity)
 have a3 :=(x3 (jd g) (b:=qI g) (h:=q1 g) (a:=fun m=>((m+8:ℕ):ℝ)^2/D)
   (Tendsto.atTop_div_const bc ((tendsto_pow_atTop (by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp (tAN 8)))) fun m φ K_ a9=>by
   set M:=m+8;have b0:(0:ℝ)<M:=by positivity
   let k0:Fin (max g 1):=⟨0,nMR g 1⟩;obtain⟨j,a0⟩:=wQ0 g φ
   set d:=jN ((xn g j.1 j.2).comp ((⟨φ,φ.continuous⟩:C(qy g,qy g)).comp (xd g k0 1)))
   have bs:(1:ℝ)≤(d:ℝ)^2:=by
    have:(1:ℝ)≤|(d:ℝ)|:=by exact_mod_cast one_le_abs a0
    nlinarith[sq_abs (d:ℝ)]
   let P:E2→qy g:=φ∘qw g;have E:∀{z:E2},|z 0| < 3/8→ContMDiffAt I2 I2 ∞ P z:=fun n =>
    φ.contMDiff.contMDiffAt.comp _ (xu g (zs n))
   let ab:qy g→E2→ℝ:=fun q y=>if kq q=j.1 then zp (y j.2) else 0
   have au:∀ q,ContDiff ℝ ∞ (ab q):=fun q=>by
    dsimp only[ab];split_ifs;· exact a4.comp (qc j.2)
    · exact cd0
   have aG:∀ q {y},y∈(eq q).target→xV (ab q y)=xn g j.1 j.2 ((eq q).symm y) +
    (if kq q=j.1 then xV (zp (1/2)) else 0):=fun q {y} hy=>by
    rw[qX (qi▸hy)];dsimp only[ab];change xV _=(if kq q=j.1 then vD j.2 _ else 0)+_
    split_ifs with h
    · change xV (zp (y j.2))=xV (zp (y j.2)-zp (1/2))+xV (zp (1/2));rw[map_sub];abel
    · simp
   have aH:∀ q y (v:E2),(fderiv ℝ (ab q) y v)^2≤Cs*‖v‖ ^ 2:=fun q y v=>by
    dsimp only[ab];split_ifs
    · have hd:HasFDerivAt (fun w:E2=>zp (w j.2)) (deriv zp (y j.2)•(proj j.2:E2 →L[ℝ] ℝ)) y:=by
       exact HasDerivAt.comp_hasFDerivAt y (a4.differentiable qe (y j.2)).hasDerivAt
        (proj j.2:E2 →L[ℝ] ℝ).hasFDerivAt
      rw[hd.fderiv];change (deriv zp (y j.2)*v j.2)^2≤_;rw[mul_pow];have hv2:v j.2^2≤‖v‖^2:=by
       rw[←sq_abs];exact sq_le_sq' (by linarith[qg v j.2,aNn (v j.2)]) (qg v j.2)
      exact mul_le_mul (b3 _) hv2 (sqN _) ac
    · simp[mlN ac (sqN _)]
   let B:qy g→E2→ℝ:=fun q z=>ab q (eq q (P z))-if kq q=j.1 then zp (1/2) else 0
   have al:∀ q {z},P z∈(eq q).source→xV (B q z)=xn g j.1 j.2 (P z):=fun q {z} hs=>by
    dsimp only[B];rw[map_sub,aG q ((eq q).map_source hs),(eq q).left_inv hs]
    split_ifs<;>simp
   have aB:∀ q,eq q∈atlas E2 (qy g):=fun _=>⟨_,_,_,_,_,rfl⟩
   have ag:∀ q {z},|z 0| < 3/8→P z∈Uq q→P z∈(eq q).source∧ContDiffAt ℝ ∞ (B q) z :=
    fun q {z} n ⟨u,hu,hp⟩ =>
     have hs:P z∈(eq q).source:=hp▸(eq q).map_target (af q hu)
     ⟨hs,((au q).contDiffAt.comp _ (((cMx
      (sMA (aB q)) hs).comp _ (E n)).contDiffAt)).sub contDiffAt_const⟩
   classical
   let v1:E2→ℝ:=fun z=>if h:∃ q∈F,P z∈Uq q then fderiv ℝ (B h.choose) z (e2 0 1) else 0
   have ak:∀ q {z},|z 0| < 3/8→P z∈Uq q→v1 z=fderiv ℝ (B q) z (e2 0 1) :=
    fun q {z} n hq=>by
     have hx:∃ q'∈F,P z∈Uq q':=by
      obtain⟨aF,h1,h2⟩:=mem_iUnion₂.mp (aa (mem_univ (P z)));exact⟨aF,h1,h2⟩
     dsimp only[v1];rw[dif_pos hx];have h1:=ag hx.choose n hx.choose_spec.2;have h2:=ag q n hq
     obtain⟨c,hc⟩:=vo h1.2.continuousAt h2.2.continuousAt (by
      filter_upwards[(E n).continuousAt.preimage_mem_nhds
       (((eq hx.choose).open_source.inter (eq q).open_source).mem_nhds ⟨h1.1,h2.1⟩)] with w ⟨w1,w2⟩
      rw[al _ w1,al q w2])
     rw[hc.fderiv_eq,fderiv_add_const]
   have av:ContinuousOn v1 {z | |z 0| < 3/8}:=fun z (n : |z 0| < 3/8)=>by
    obtain⟨q,_,hq⟩:=mem_iUnion₂.mp (aa (mem_univ (P z)))
    exact(((cAp ℝ ℝ (e2 0 1)).continuous.continuousAt.comp
     (((ag q n hq).2.of_le (by simp:(1:WithTop ℕ∞)≤∞)).continuousAt_fderiv one_ne_zero)).congr (by
     filter_upwards[(isOpen_lt (continuous_abs.comp (qN 0)) cc0).mem_nhds n,
      (E n).continuousAt.preimage_mem_nhds (aD q hq)] with w w1 w2
     exact(ak q w1 w2).symm)).continuousWithinAt
   set X:ℝ:=1/(2*(M:ℝ));have ae:X<3/8:=by
    rw[div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith[show(8:ℝ)≤M by exact_mod_cast Nat.le_add_left 8 m]
   let Ω:Set E2:={z | |z 0| < X∧z 1∈Ioo (0:ℝ) 1}
   have aI:IsOpen Ω:=(isOpen_lt (continuous_abs.comp (qN 0)) cc0).inter (isOpen_Ioo.preimage (qN 1))
   let l:E2→ℝ:=fun z=>zu m (z 0) (z 1)*v1 z^2;let Q:qy g→Set E2:=fun q=>{z∈Ω | P z∈Uq q}
   have bk:∀ q∈F,(∫⁻ u in k ⁻¹' Q q,ofReal (l (k u))) ≤
    ofReal (K_*Cs)*volume (k ⁻¹' Vq q):=fun q _=>by
    let Ψ:E2→E2:=fun z=>eq q (P z);have ad:∀{z},z∈Q q→P z∈(eq q).source∧Ψ z∈Vq q:=fun⟨_,u,hu,hp⟩ =>
     ⟨hp▸(eq q).map_target (af q hu),by dsimp[Ψ];rwa[←hp,(eq q).right_inv (af q hu)]⟩
    have bj:IsOpen (Q q):=isOpen_iff_mem_nhds.mpr fun z n =>
     inter_mem (aI.mem_nhds n.1) ((E (n.1.1.trans ae)).continuousAt.preimage_mem_nhds (aD q n.2))
    have aj:∀{z},z∈Q q→DifferentiableAt ℝ Ψ z:=fun n =>(((cMx (sMA (aB q)) (ad n).1).comp _
      (E (n.1.1.trans ae))).contDiffAt).differentiableAt qe
    have bl:∀ z∈Q q,l z≤K_*Cs*|(fderiv ℝ Ψ z).det|:=fun z n=>by
     have a5:=n.1.1.trans ae;have ar:=zs a5;set Fz:=zu m (z 0) (z 1)
     have an:0<Fz:=lLe z1p ((qO m).2.1 _ _);set A:=fderiv ℝ Ψ z;set y:=Ψ z
     let dC:=mfderiv I2 I2 (qw g) z;let L:=mfderiv I2 I2 φ (qw g z)
     let S:E2:=e2 1 0;let O:E2:=e2 0 1
     have aU:(qI g m).inner _ (dC O) (dC O)=1:=by rw[(vP g m ar O).2];simp[O]
     have aw:(qI g m).inner _ (dC (Fz⁻¹•S)) (dC (Fz⁻¹•S))=1:=by
      rw[(vP g m ar _).2];simp only[S,pMA,smul_eq_mul,cons_val_zero,cons_val_one,
       mul_one,mul_zero,zero_pow two_ne_zero,add_zero]
      change Fz^2*(Fz⁻¹)^2=1;rw[inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 an.ne')]
     have bd:(qI g m).inner _ (dC O) (dC (Fz⁻¹•S))=0:=by
      have hd:dC (O+Fz⁻¹•S)=dC O+dC (Fz⁻¹•S):=map_add dC O (Fz⁻¹•S)
      have h:=(vP g m ar (O+Fz⁻¹•S)).2;change (qI g m).inner _ (dC (O+Fz⁻¹•S)) _=_ at h
      rw[hd,qA0 (qI g m),aU,aw] at h
      have hr:zu m (z 0) (z 1)^2*(O+Fz⁻¹•S) 0^2+(O+Fz⁻¹•S) 1^2=2:=by
       simp only[S,O,PiLp.add_apply,pMA,smul_eq_mul,cons_val_zero,cons_val_one,
        mul_one,mul_zero,zero_add,add_zero,one_pow]
       change Fz^2*(Fz⁻¹)^2+1=2;rw[inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 an.ne')];norm_num
      linarith[h.trans hr]
     have aC:∀ V U:E2,(q1 g).inner (P z) (L (dC V)) (L (dC U)) =
      xK g (kq q) y*(A V 0*A U 0+A V 1*A U 1):=fun V U=>by
      have bq:(eq q).symm∘Ψ =ᶠ[𝓝 z] P:=evM
       ((E a5).continuousAt.preimage_mem_nhds ((eq q).open_source.mem_nhds (ad n).1))
       fun _ hw=>(eq q).left_inv hw
      have ba:=(mfderiv_comp z (φ.contMDiff.contMDiffAt.mdifferentiableAt qe)
       ((xu g ar).mdifferentiableAt qe)).symm.trans (bq.mfderiv_eq.symm.trans
       (mfderiv_comp z ((cSM (sMA (aB q))
        (af q (ad n).2)).mdifferentiableAt qe) (aj n).mdifferentiableAt))
      have ht:∀ r (hr:(eq q).symm y=r) (a1 a2:TSp I2 r) (b1 b2:TSp I2 ((eq q).symm y)),
       (a1:E2)=b1→(a2:E2)=b2→(q1 g).inner r a1 a2=(q1 g).inner _ b1 b2:=by
       rintro _ rfl a1 a2 b1 b2 h1 h2;rw[show a1=b1 from h1,show a2=b2 from h2]
      refine(ht _ ((eq q).left_inv (ad n).1) _ _ _ _
       (cAg (fun T=>T V) ba) (cAg (fun T=>T U) ba)).trans ?_
      simp only[mfderiv_eq_fderiv]
      exact(vf g (k:=kq q) (x:=xq q) (m:=aR q) (hδ1:=ay q) (hok:=aL q) cd0 (fun _=>z1p)
       (fun _ _ _=>rfl) (fun _ _=>rfl) (qi▸af q (ad n).2) (A V) (A U)).trans (by rw[ite_self];ring)
     refine wQ1 A ((xl g (kq q)).2.1 y (aL q y (bSB (half_le_self (ai q).le) (ad n).2))).1 an ac
      (by dsimp only;rw[←aC O O,←aC (Fz⁻¹•S) (Fz⁻¹•S),←aC O (Fz⁻¹•S)]
          exact a9.2 (qw g z) (dC O) (dC (Fz⁻¹•S)) aU aw bd) ?_
     rw[ak q a5 n.2,show fderiv ℝ (B q) z O=fderiv ℝ (ab q) y (A O) by
      dsimp only[B];rw[fderiv_sub_const];change fderiv ℝ (ab q∘Ψ) z O=_
      rw[fderiv_comp z ((au q).differentiable qe y) (aj n)];rfl]
     exact aH q y (A O)
    have aX:mSp (k ⁻¹' Q q):=(bj.preimage k.continuous).measurableSet
    have aM:InjOn (k.symm∘Ψ∘k) (k ⁻¹' Q q):=fun b7 h₁ b6 h₂ he=>by
     have:=cAg (fun w=>(eq q).symm (k w)) he
     simp only[Ψ,comp_apply,k.apply_symm_apply,(eq q).left_inv (ad h₁).1,
      (eq q).left_inv (ad h₂).1] at this
     obtain⟨S,b,eb⟩:=jy g (h₁.1.1.trans ae) (h₂.1.1.trans ae) (φ.injective this)
     have bv:b=0:=abs_lt_one_iff.mp (by
      have : |(b:ℝ)| < 1:=abs_lt.mpr ⟨by linarith[h₁.1.2.1,h₂.1.2.2],by linarith[h₁.1.2.2,h₂.1.2.1]⟩
      exact_mod_cast this)
     exact k.injective (qf S (by simp[bv] at eb;linarith))
    have aE:0≤K_*Cs:=mlN (by linarith[a9.1]) ac
    refine(setLIntegral_mono' aX fun u hu=>?_).trans
     ((lintegral_const_mul' (μ:=volume.restrict (k ⁻¹' Q q)) (ofReal (K_*Cs))
      (fun u=>ofReal |((k.symm.toContinuousLinearMap.comp (fderiv ℝ Ψ (k u))).comp
       k.toContinuousLinearMap).det|) ofReal_ne_top).trans_le ?_)
    · rw[←ENNReal.ofReal_mul aE,wW (fderiv ℝ Ψ (k u))];exact ofReal_le_ofReal (bl _ hu)
    · have ax:=lIm volume aX (fun u hu=>(k.symm.hasFDerivAt.comp u ((aj hu).hasFDerivAt.comp u
        k.hasFDerivAt)).hasFDerivWithinAt) aM (fun _=>1)
      simp only[mul_one,setLIntegral_one,←ContinuousLinearMap.comp_assoc] at ax;rw[←ax]
      exact mlL (measure_mono (by rintro _ ⟨u,hu,hy⟩;rw[←hy];simpa using(ad hu).2)) zero_le
   have be:(∫⁻ u in k ⁻¹' Ω,ofReal (l (k u)))≤ofReal (K_*Cs)*Vtot:=by
    have aO:k ⁻¹' Ω ⊆ ⋃ q∈F,k ⁻¹' Q q:=fun u hu=>by
     obtain⟨q,qF,qU⟩:=mem_iUnion₂.mp (aa (mem_univ (P (k u))));exact mem_iUnion₂.mpr ⟨q,qF,hu,qU⟩
    have aK:∀ G:Finset (qy g),(∫⁻ u in ⋃ q∈G,k ⁻¹' Q q,ofReal (l (k u))) ≤
     ∑ q∈G,∫⁻ u in k ⁻¹' Q q,ofReal (l (k u)):=fun G=>by
     classical
     refine Finset.induction_on G (by simp) fun a s has ih=>?_
     rw[set_biUnion_insert,sum_insert has]
     exact(lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    exact(lintegral_mono_set aO).trans
     ((aK F).trans ((sum_le_sum bk).trans_eq (mul_sum _ _ _).symm))
   let fC:E2→vE:=fun z=>xn g j.1 j.2 (P z);have am:∀{z:E2},|z 0| < 3/8→ContinuousAt fC z:=fun n =>
    (xn g j.1 j.2).continuous.continuousAt.comp (E n).continuousAt
   have bh:∀ x∈Ioo (-X) X,ofReal ((M:ℝ)^3/2) ≤∫⁻ y in Ioo (0:ℝ) 1,ofReal (l (e2 x y)):=fun x hx=>by
    have aS : |x| < X:=abs_lt.mpr hx;have ah:=aS.trans ae
    have a7:∀{s},s∈Icc (0:ℝ) 1→|s*x| < 3/8:=fun hs=>by
     rw[abs_mul,abs_of_nonneg hs.1];exact(mul_le_of_le_one_left (aNn x) hs.2).trans_lt ah
    have hH:=kc (H:=fun p:ℝ×ℝ=>fC (e2 (p.1*x) p.2))
     (fun p hp=>((am (a7 hp.1)).comp (q3 (by fun_prop) cf2).continuousAt).continuousWithinAt)
     fun s hs=>cAg (xn g j.1 j.2∘φ) (by
      unfold qw;rw[dif_pos (zs (a7 hs)),dif_pos (zs (a7 hs))]
      exact cAg vW (sEx (pEx rfl (qh.mpr ⟨0,1,qf (by simp[qa]) (by simp[qa])⟩))))
    have b5:qx (fun y=>fC (e2 0 y))=d:=(kx _).symm▸vl (fun y _=>((am (by simp)).comp
      (q3 cc0 ci0).continuousAt).continuousWithinAt)
     fun y _=>cAg (xn g j.1 j.2∘φ) (by
      unfold qw;rw[dif_pos (zs (z:=e2 0 y) (by simp))];rfl)
    have a6:Continuous (fun y=>v1 (e2 x y)):=continuous_iff_continuousAt.mpr fun y =>
     (av.continuousAt ((isOpen_lt (continuous_abs.comp (qN 0))
      cc0).mem_nhds ah)).comp (q3 cc0 ci0).continuousAt
    obtain⟨Y,bb,bw,bx⟩:=zw (α:=fun y=>fC (e2 x y)) fun y _ =>
     ((am ah).comp (q3 cc0 ci0).continuousAt).continuousWithinAt
    have bz:∀ y∈Ioo (0:ℝ) 1,HasDerivAt Y (v1 (e2 x y)) y:=fun y hy=>by
     obtain⟨q,_,hq⟩:=mem_iUnion₂.mp (aa (mem_univ (P (e2 x y))));obtain⟨hs,bu⟩:=ag q ah hq
     have aY:HasDerivAt (fun s=>B q (e2 x s)) (v1 (e2 x y)) y:=ak q ah hq ▸
      (bu.differentiableAt qe).hasFDerivAt.comp_hasDerivAt y
       (vk (dC0 y x) (dId y))
     obtain⟨c,hc⟩:=vo (bb.continuousAt (Icc_mem_nhds hy.1 hy.2)) aY.continuousAt (by
       filter_upwards[Ioo_mem_nhds hy.1 hy.2,
        ((E ah).continuousAt.comp (q3 cc0 ci0).continuousAt).preimage_mem_nhds
         ((eq q).open_source.mem_nhds hs)] with s aW (bi:P (e2 x s)∈(eq q).source)
       rw[bw s ⟨aW.1.le,aW.2.le⟩,al q bi])
     exact(aY.add_const (c:ℝ)).congr_of_eventuallyEq hc
    have aT:Continuous (fun y=>zu m x y):=(qO m).1.continuous.comp (f:=fun y=>e2 x y) (q3 cc0 ci0)
    have aZ:=zP aT a6 fun y =>lLe z1p ((qO m).2.1 x y)
    rw[iFL z01 bb bz (a6.intervalIntegrable 0 1),←bx,show qx (fun y=>fC (e2 x y))=d by
      simpa[b5] using hH.symm] at aZ
    have aQ:0≤∫ y in 0..1,l (e2 x y):=iNn z01
     fun y _=>mlN (le_trans z01 ((qO m).2.1 x y)) (sqN _)
    have h1:=bs.trans (aZ.trans (mlL (jM m aS.le) aQ));have bp:(M:ℝ)^3/2≤∫ y in 0..1,l (e2 x y):=by
     exact(one_div_div (2:ℝ) ((M:ℝ)^3))▸(div_le_iff₀ (show(0:ℝ)<2/(M:ℝ)^3 by positivity)).mpr h1
    refine(ofReal_le_ofReal bp).trans_eq ?_
    rw[iLe z01,iIo,oRI (f:=fun y=>l (e2 x y))
     ((aT.mul (a6.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
     (of_forall fun y=>mlN (le_trans z01 ((qO m).2.1 x y)) (sqN _))]
   have bo:ofReal ((M:ℝ)^2/2)≤∫⁻ u in k ⁻¹' Ω,ofReal (l (k u)):=by
    let ao:(ℝ×ℝ) ≃ᵐ (Fin 2→ℝ):=MeasurableEquiv.finTwoArrow.symm
    have aV:∀ p:ℝ×ℝ,k (ao p)=e2 p.1 p.2:=fun p=>qf (by simp[k,ao]) (by simp[k,ao])
    have br:ContinuousOn (fun p:ℝ×ℝ=>ofReal (l (e2 p.1 p.2))) (Ioo (-X) X×ˢIoo (0:ℝ) 1) :=
     ENNReal.continuous_ofReal.comp_continuousOn ((((qO m).1.continuous.continuousOn).mul
      ((av.mono fun z (n:z∈Ω)=>n.1.trans ae).pow 2)).comp
      (q3 cf1 cf2).continuousOn fun p hp=>⟨abs_lt.mpr hp.1,hp.2⟩)
    have aA:=(mIo (a:=-X) (b:=X)).prod (mIo (a:=(0:ℝ)) (b:=1))
    rw[←(volume_preserving_finTwoArrow ℝ).symm.setLIntegral_comp_preimage_emb
     ao.measurableEmbedding,show ao ⁻¹' (k ⁻¹' Ω)=Ioo (-X) X×ˢIoo (0:ℝ) 1 by
      ext ⟨a,b⟩;simp[aV,Ω,abs_lt]]
    refine((le_of_eq ?_).trans (setLIntegral_mono' mIo bh)).trans_eq
     ((setLIntegral_prod (μ:=volume) (ν:=volume) _ (br.aemeasurable aA)).symm.trans
      (setLIntegral_congr_fun aA (g:=fun p=>ofReal (l (k (ao p))))
       (fun p _=>cAg (fun z=>ofReal (l z)) (aV p).symm)))
    rw[setLIntegral_const,Real.volume_Ioo,show X - -X=1/(M:ℝ) by dsimp[X];ring,
     ←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp[b0.ne']
   have bf:=toReal_mono (mul_ne_top ofReal_ne_top aq.ne) (bo.trans be)
   have aE:0≤K_*Cs:=mlN (by linarith[a9.1]) ac
   rw[toReal_ofReal (by positivity),toReal_mul,toReal_ofReal aE] at bf
   rw[div_le_iff₀ bc];dsimp only[D];nlinarith[toReal_nonneg (a:=Vtot)])
 refine fun h=>?_
 have ap:=a3.1;have hm:Tendsto (fun m=>zr (jd g) (qI g m) h) atTop atTop :=
  tendsto_atTop_atTop.mpr fun R=>(tendsto_atTop_atTop.mp ap
   (R+zr (jd g) h (q1 g))).imp fun N hN m hm=>by
    linarith[hN m hm,(j5 (jd g)).2.2.2 (qI g m) h (q1 g)]
 exact⟨hm,tendsto_atTop_mono (fun m=>zy (jd g) _ h) hm⟩
private lemma vV (g h : qB qr) : IsConformalMetric g h↔∃(k:E2 → ℝ) (c:ContDiff ℝ ∞ k) (r:∀ x,0<k x)
  (l:∀ x a b,k (x+qa a b)=k x),h=qV g k c r l:=by
 refine⟨fun⟨f,hf,n,B⟩=>?_,fun⟨k,c,r,q,he⟩=>?_⟩
 · let k:E2→ℝ:=fun x=>√(f (qd x))
   have c:ContDiff ℝ ∞ k:=kU (contMDiff_iff_contDiff.mp (hf.comp zm)) fun x=>n (qd x)
   have m:∀ x,0<k x:=fun x=>sqrt_pos.mpr (n (qd x))
   have l:∀ x a b,k (x+qa a b)=k x:=fun x a b=>by simp[k,q5]
   refine⟨k,c,m,l,?_⟩;cases h with | mk hi _ _ _ =>
   dsimp only[qV];congr;ext p u v;obtain⟨x,rfl⟩:=qRp p;change hi (qd x) u v=_
   have h1:hi (qd x) u v=f (qd x)*g.inner (qd x) u v:=B (qd x) u v;have h2:=qR g c m l x u v
   dsimp only[k] at h2;rw[sq_sqrt (n (qd x)).le] at h2;exact h1.trans h2.symm
 · subst he;let f:qr→ℝ:=qLf (s:=k3) (fun x=>k x^2) fun x y ⟨a,b,E⟩=>by
    have h':x-y=qa a b:=E;rw[show x=y+qa a b by rw[←h'];abel,q y a b]
   have z:ContMDiff I2 I1 ∞ f:=fun p=>by
    obtain⟨x,rfl⟩:=qRp p
    exact(((c.pow 2).contMDiff.contMDiffAt.comp (qd x)
     (kG x ⟨x,mBS (by norm_num),rfl⟩)).congr_of_eventuallyEq
     (evM ((q4 x).open_source.mem_nhds ⟨x,mBS (by norm_num),rfl⟩) fun _ ⟨y,F,G⟩=>by
       subst G;simp only[comp_apply,z1 x y F];rfl))
   exact⟨f,z,fun p=>by obtain⟨x,rfl⟩:=qRp p;exact sq_pos_of_pos (r x),
    fun p u v=>by obtain⟨x,rfl⟩:=qRp p;exact qR g c r q x u v⟩
private lemma k7 (g : qB qr) : torusArea g = qj g :=
 iCg fun _ _=>iCg fun _ _=>by dsimp only[zx];simp only[xi];rfl
private lemma yd (g : qB qr) (a b : ℤ) :
 torusHomologyExtremalLength g a b=zh g a b:=by
 unfold torusHomologyExtremalLength zh vj;congr 1;ext R
 exact⟨fun⟨h,n,m⟩=>let ⟨k,c,l,f,he⟩:=(vV g h).mp n;⟨k,c,l,f,he▸m.trans (by rw[k7];rfl)⟩,
  fun⟨k,c,l,f,m⟩=>⟨qV g k c l f,(vV g _).mpr ⟨k,c,l,f,rfl⟩,m.trans (by rw[k7];rfl)⟩⟩
private def yj : FirstCohomology TwoTorus ≃+ (Fin 2 → ℤ) := by
 let c:Fin (max 1 1):=⟨0,nMR 1 1⟩
 let φ:TwoTorus ≃ₜ qy 1 :={
   toFun:=fun q=>vW ⟨(c,q),⟨fun h=>by omega,fun h=>by omega⟩⟩
   invFun:=qLf (fun a:vS 1=>a.1.2) fun a b h=>by
    rcases h with rfl | ⟨_,_⟩ | ⟨_,_⟩
    · rfl
    · exact absurd b.1.1.2 (by omega)
    · exact absurd a.1.1.2 (by omega)
   left_inv:=fun _=>rfl
   right_inv:=fun p=>by
    obtain⟨⟨⟨k,_⟩,_⟩,rfl⟩:=qRp p;have f:k=c:=Fin.ext (by omega);subst f;rfl
   continuous_toFun:=continuous_quot_mk.comp (cSMk (cc0.prodMk ci0) _)
   continuous_invFun:=cql _ (cf2.comp csv) }
 exact(va φ).symm.trans (jz (g:=1) le_rfl)
private lemma zL (c : E2) (e : OPH TwoTorus Plane) :
 IsTorusBallChart c e↔e=q4 c :=
 ⟨fun⟨h1,h2,h3,_⟩=>e.ext (q4 c) (fun q=>cFn h1 q) (fun x=>cFn h2 x) h3,
  fun h=>h▸⟨rfl,rfl,rfl,rfl⟩⟩
private def yp : TorusGeometry where
 atlas_spec:=ext fun e=>⟨fun⟨c,h⟩=>⟨c,(zL c e).mpr h.symm⟩,fun⟨c,h⟩=>⟨c,((zL c e).mp h).symm⟩⟩
 chartAt_spec _:=⟨rfl,rfl,rfl,rfl⟩
 ori:=qu
 ori_pos x:=by simp only[xi];change 0<(e2 1 0) 0*(e2 0 1) 1-(e2 1 0) 1*(e2 0 1) 0;simp
 flatMet:=qb
 flatMet_pullback τ hτ x w:=by simp only[xi];exact(zA τ hτ x w).trans (by ring)
private lemma yr [cT : ChS Plane TwoTorus] (M : TorusGeometry) :
 cT=instChartedTor2:=by
 have ha:cT.atlas=instChartedTor2.atlas:=M.atlas_spec.trans (ext fun e =>
  ⟨fun⟨c,h⟩=>⟨c,((zL c e).mp h).symm⟩,fun⟨c,h⟩=>⟨c,(zL c e).mpr h.symm⟩⟩)
 have a:cT.chartAt=instChartedTor2.chartAt :=funext fun q=>(zL q.out _).mp (M.chartAt_spec q)
 cases cT;cases hc:instChartedTor2;rw[hc] at ha a;dsimp only at ha a;subst ha a;rfl
private lemma yl (M : @TorusGeometry instChartedTor2) : (∀ b a,teichmullerDist M.ori b a=ze qu b a ∧
  moduliDist M.ori b a=zr qu b a) ∧
 (∀ τ hτ,M.flatMet τ hτ = qb τ hτ):=by
 have k:∀ φ:Dif I2 I2 qr qr ∞,IsOrientationPreserving M.ori φ↔zO qu φ:=fun φ=>by
  have c:∀ p u v,0<M.ori.form p u v↔0<qu.form p u v:=fun p u v=>by
   obtain⟨x,rfl⟩:=qRp p;have f:=M.ori_pos x;simp only[xi] at f
   change 0<M.ori.form (qd x) u v↔0<qu.form (qd x) u v
   exact(cAg (0 < ·) (je (M.ori.form (qd x)) (M.ori.alt (qd x)) u v)).to_iff.trans
    (mul_pos_iff_of_pos_right f)
  exact⟨fun h p u v f=>(c _ _ _).mp (h p u v ((c _ _ _).mpr f)),
   fun h p u v f=>(c _ _ _).mpr (h p u v ((c _ _ _).mp f))⟩
 refine⟨fun b a=>⟨by
  unfold ze teichmullerDist;simp_rw[k],
  by unfold zr moduliDist;simp_rw[k]⟩,fun τ hτ=>?_⟩
 have n:∀ x w,(M.flatMet τ hτ).inner (qd x) w w=(qb τ hτ).inner (qd x) w w :=
  fun x w=>by
   have h:(M.flatMet τ hτ).inner (qd x) (mfderiv I2 I2 qd x w) (mfderiv I2 I2 qd x w)=_ :=
    M.flatMet_pullback τ hτ x w
   rw[show mfderiv I2 I2 qd x w=w from xi x w] at h
   exact(h.trans (by ring)).trans (zA τ hτ x w).symm
 cases hm:M.flatMet τ hτ with | mk hi _ _ _ =>
 dsimp only[qb,k8];congr;ext p u v;obtain⟨x,rfl⟩:=qRp p
 have h1:=n x (u+v);have h2:=n x u;have h3:=n x v
 have h0:=(qA0 (M.flatMet τ hτ) (qd x) u v).symm.trans (h1.trans (qA0 (qb τ hτ) (qd x) u v))
 rw[hm] at h0 h2 h3;dsimp only at h0 h2 h3
 change hi (qd x) u v=(qb τ hτ).inner (qd x) u v;linarith only[h0,h2,h3]
end

/-- On every closed connected smooth surface `(S, g)`, the intrinsic Riemannian distance
`riemannianDist g` is a globally bounded metric: nonnegative, zero on the diagonal, strictly
positive off the diagonal, symmetric, satisfying the triangle inequality, and bounded on `S`. -/
theorem riemannianDist_metric (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] (g : RiemannianMetric S) :
    (∀ p q : S, 0 ≤ riemannianDist g p q) ∧
    (∀ p : S, riemannianDist g p p = 0) ∧
    (∀ p q : S, p ≠ q → 0 < riemannianDist g p q) ∧
    (∀ p q : S, riemannianDist g p q = riemannianDist g q p) ∧
    (∀ p q r : S, riemannianDist g p r ≤ riemannianDist g p q + riemannianDist g q r) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ p q : S, riemannianDist g p q ≤ D) :=
  ⟨kl g, j3 g, fun _ _ => yk g, w6 g, zj g,
    wK g⟩

/-- On every compact oriented smooth surface `(S, ori)`, `teichmullerDist ori` is a finite
pseudometric on `RiemannianMetric S`. -/
theorem teichmullerDist_pseudometric (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] (ori : Orientation S) :
    (∀ g : RiemannianMetric S, teichmullerDist ori g g = 0) ∧
    (∀ g₁ g₂ : RiemannianMetric S, 0 ≤ teichmullerDist ori g₁ g₂) ∧
    (∀ g₁ g₂ : RiemannianMetric S, teichmullerDist ori g₁ g₂ = teichmullerDist ori g₂ g₁) ∧
    (∀ g₁ g₂ g₃ : RiemannianMetric S,
      teichmullerDist ori g₁ g₃ ≤ teichmullerDist ori g₁ g₂ + teichmullerDist ori g₂ g₃) :=
  vz ori

/-- On every compact oriented smooth surface `(S, ori)`, `moduliDist ori` is a finite pseudometric
on `RiemannianMetric S`. -/
theorem moduliDist_pseudometric (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] (ori : Orientation S) :
    (∀ g : RiemannianMetric S, moduliDist ori g g = 0) ∧
    (∀ g₁ g₂ : RiemannianMetric S, 0 ≤ moduliDist ori g₁ g₂) ∧
    (∀ g₁ g₂ : RiemannianMetric S, moduliDist ori g₁ g₂ = moduliDist ori g₂ g₁) ∧
    (∀ g₁ g₂ g₃ : RiemannianMetric S,
      moduliDist ori g₁ g₃ ≤ moduliDist ori g₁ g₂ + moduliDist ori g₂ g₃) :=
  j5 ori

/-- On every nonempty compact oriented smooth surface `(S, ori)`, the moduli-space distance never
exceeds the Teichmueller distance. -/
theorem moduliDist_le_teichmullerDist (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] [Nonempty S]
    (ori : Orientation S) (g₁ g₂ : RiemannianMetric S) :
    moduliDist ori g₁ g₂ ≤ teichmullerDist ori g₁ g₂ :=
  zy ori g₁ g₂

/-- Positive tensor-level continuity criterion: on every closed connected oriented smooth surface
`(S, ori)`, if `(1 - eps_m)^2 g <= g_m <= (1 + eps_m)^2 g` pointwise on tangent vectors with
`eps_m -> 0`, then `d_{g_m} -> d_g` uniformly on `S x S` and both `teichmullerDist ori g_m g -> 0`
and `moduliDist ori g_m g -> 0`. -/
theorem teichmuller_continuous_of_metric_uniform (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
    (ori : Orientation S) (g : RiemannianMetric S) (gSeq : ℕ → RiemannianMetric S)
    (ε : ℕ → ℝ) (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hbd : ∀ m p u, (1 - ε m) ^ 2 * g.inner p u u ≤ (gSeq m).inner p u u ∧
      (gSeq m).inner p u u ≤ (1 + ε m) ^ 2 * g.inner p u u) :
    TendstoUniformly (fun m (pq : S × S) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : S × S => riemannianDist g pq.1 pq.2) Filter.atTop ∧
    Filter.Tendsto (fun m => teichmullerDist ori (gSeq m) g) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m => moduliDist ori (gSeq m) g) Filter.atTop (nhds 0) :=
  jc ori g gSeq ε hε hbd

/-- The standard two-torus `TwoTorus = R^2 / Z^2` is a compact connected Hausdorff space carrying
a smooth `TorusGeometry` structure and having first integral cohomology `H^1(T^2; Z) = Z^2`. -/
theorem exists_torusGeometry :
    T2Space TwoTorus ∧ CompactSpace TwoTorus ∧ ConnectedSpace TwoTorus ∧
      Nonempty (FirstCohomology TwoTorus ≃+ (Fin 2 → ℤ)) ∧
      ∃ (cT : ChartedSpace Plane TwoTorus),
        @IsManifold ℝ _ Plane _ _ Plane _ (𝓡 2) ∞ TwoTorus _ cT ∧ Nonempty (@TorusGeometry cT) :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨yj⟩,
    inferInstance, inferInstance, ⟨yp⟩⟩

/-- Real-analytic trigonometric-polynomial periodic sieve on `T^2 = R^2 / Z^2`: for every smooth
`TorusGeometry` `M` and `hI : 0 < I.im`, the explicit trigonometric-polynomial metrics `g_m`
pulling back to `(1 + (m + 5)^3 cos(pi x)^(2 (m + 5)^3) (1 - cos((m + 5) pi y)^(2 (m + 5)^8)))^2
dx^2 + dy^2` have distances converging uniformly to `d_{g_i}` at rate `4 / (m + 5)`, while
escaping to `+infty` in both moduli space and Teichmueller space relative to every smooth
Riemannian metric `h` on `TwoTorus`. -/
theorem torus_analytic_sieve_cusp_escape [ChartedSpace Plane TwoTorus]
    [IsManifold (𝓡 2) ∞ TwoTorus] (M : TorusGeometry) (hI : 0 < Complex.I.im) :
    ∃ gSeq : ℕ → RiemannianMetric TwoTorus,
      (∀ (m : ℕ) (x w : Plane),
        (gSeq m).inner (torusProj x) (mfderiv (𝓡 2) (𝓡 2) torusProj x w)
          (mfderiv (𝓡 2) (𝓡 2) torusProj x w) =
          (1 + ((m + 5 : ℕ) : ℝ) ^ 3 * Real.cos (Real.pi * x 0) ^ (2 * (m + 5) ^ 3) *
            (1 - Real.cos (((m + 5 : ℕ) : ℝ) * Real.pi * x 1) ^ (2 * (m + 5) ^ 8))) ^ 2 *
            w 0 ^ 2 + w 1 ^ 2) ∧
      (∀ m p q, riemannianDist (M.flatMet Complex.I hI) p q ≤ riemannianDist (gSeq m) p q ∧
        riemannianDist (gSeq m) p q ≤
          riemannianDist (M.flatMet Complex.I hI) p q + 4 / ((m + 5 : ℕ) : ℝ)) ∧
      TendstoUniformly (fun m (pq : TwoTorus × TwoTorus) => riemannianDist (gSeq m) pq.1 pq.2)
        (fun pq : TwoTorus × TwoTorus => riemannianDist (M.flatMet Complex.I hI) pq.1 pq.2)
        Filter.atTop ∧
      (∀ h : RiemannianMetric TwoTorus,
        Filter.Tendsto (fun m => moduliDist M.ori (gSeq m) h) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun m => teichmullerDist M.ori (gSeq m) h) Filter.atTop Filter.atTop) := by
  obtain rfl := yr M; obtain ⟨hd, hf⟩ := yl M
  obtain ⟨hb, hu, he⟩ := wO
  refine ⟨fun m => zi (m + 5), fun m x w => by
      simp only [xi]
      change qH (m + 5) x ^ 2 * (w 0 * w 0) + 0 * _ + 1 * (w 1 * w 1) = _
      unfold qH; ring,
    by rw [hf, ← vI]; exact hb,
    by rw [hf, ← vI]; exact hu,
    fun h => by simp_rw [(hd _ h).1, (hd _ h).2]; exact he h⟩

/-- All-genus moduli-space and Teichmueller-space cusp escape: there exists a family `S` of closed
connected oriented smooth surfaces indexed by the genus `g >= 1`, pairwise non-homeomorphic and
satisfying `H^1(S g; Z) = Z^(2 g)`, each carrying a smooth base metric `g_0` and a sequence `(g_m)`
of smooth Riemannian metrics with genus-independent uniform distance estimate `0 <= d_{g_m} -
d_{g_0} <= 4 / (m + 8)` such that both `moduliDist` and `teichmullerDist` from `g_m` to every
smooth Riemannian metric `h` on `S g` diverge to `+infty`. -/
theorem all_genus_moduli_cusp_escape :
    ∃ (S : ℕ → Type) (tS : ∀ g, TopologicalSpace (S g)) (cS : ∀ g, ChartedSpace Plane (S g)),
      (∀ g, @T2Space (S g) (tS g)) ∧
      (∀ g, @CompactSpace (S g) (tS g)) ∧
      (∀ g, @ConnectedSpace (S g) (tS g)) ∧
      (∀ g, @IsManifold ℝ _ Plane _ _ Plane _ (𝓡 2) ∞ (S g) (tS g) (cS g)) ∧
      (∀ g, 1 ≤ g → Nonempty (@FirstCohomology (S g) (tS g) ≃+ (Fin (2 * g) → ℤ))) ∧
      (∀ g₁ g₂, 1 ≤ g₁ → 1 ≤ g₂ →
        Nonempty (@Homeomorph (S g₁) (S g₂) (tS g₁) (tS g₂)) → g₁ = g₂) ∧
      (∀ g, 1 ≤ g →
        ∃ (ori : @Orientation (S g) (tS g) (cS g))
          (g₀ : @RiemannianMetric (S g) (tS g) (cS g))
          (gSeq : ℕ → @RiemannianMetric (S g) (tS g) (cS g)),
          (∀ m p q, @riemannianDist (S g) (tS g) (cS g) g₀ p q ≤
              @riemannianDist (S g) (tS g) (cS g) (gSeq m) p q ∧
            @riemannianDist (S g) (tS g) (cS g) (gSeq m) p q ≤
              @riemannianDist (S g) (tS g) (cS g) g₀ p q + 4 / ((m + 8 : ℕ) : ℝ)) ∧
          @TendstoUniformly (S g × S g) ℝ _ _
            (fun m pq => @riemannianDist (S g) (tS g) (cS g) (gSeq m) pq.1 pq.2)
            (fun pq => @riemannianDist (S g) (tS g) (cS g) g₀ pq.1 pq.2) Filter.atTop ∧
          (∀ h : @RiemannianMetric (S g) (tS g) (cS g),
            Filter.Tendsto (fun m => @moduliDist (S g) (tS g) (cS g) ori (gSeq m) h)
              Filter.atTop Filter.atTop ∧
            Filter.Tendsto (fun m => @teichmullerDist (S g) (tS g) (cS g) ori (gSeq m) h)
              Filter.atTop Filter.atTop)) :=
  ⟨qy, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ hg => ⟨jz hg⟩, fun _ _ h1 h2 => ym h1 h2,
    fun g hg => ⟨jd g, q1 g, qI g, wQ hg⟩⟩

/-- Disproof of the primary Teichmueller-space continuity statement. -/
theorem not_teichmuller_continuity : ¬ TeichmullerContinuity := fun hT => by
  obtain ⟨_, hU, hE⟩ := wQ (g := 1) le_rfl
  exact not_tendsto_nhds_of_tendsto_atTop (hE (q1 1)).2 0
    (hT (qy 1) (jd 1) (q1 1) (qI 1) hU)

/-- Disproof of the secondary moduli-space continuity statement. -/
theorem not_moduli_continuity : ¬ ModuliContinuity := fun hM => by
  obtain ⟨_, hU, hE⟩ := wQ (g := 1) le_rfl
  exact not_tendsto_nhds_of_tendsto_atTop (hE (q1 1)).1 0
    (hM (qy 1) (jd 1) (q1 1) (qI 1) hU)

/-- Negative resolution of MathOverflow Question 247132 in both its primary (Teichmueller-space)
and secondary (moduli-space) formulations. -/
theorem mathoverflow_247132 : ¬ (TeichmullerContinuity ∨ ModuliContinuity) :=
  fun h => h.elim not_teichmuller_continuity not_moduli_continuity

/-- Exact Teichmueller distance between unit-marked flat metrics on `T^2`: for all `tau_1` and
`tau_2` in `H`, `d_T(g_{tau_1}, g_{tau_2}) = (1 / 2) d_H(tau_1, tau_2)`. -/
theorem torus_teichmullerDist_flat [ChartedSpace Plane TwoTorus] [IsManifold (𝓡 2) ∞ TwoTorus]
    (M : TorusGeometry) {τ₁ τ₂ : ℂ} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    teichmullerDist M.ori (M.flatMet τ₁ h₁) (M.flatMet τ₂ h₂) =
      (1 / 2) * hyperbolicDist τ₁ τ₂ := by
  obtain rfl := yr M; obtain ⟨hd, hf⟩ := yl M
  rw [(hd _ _).1, hf, hf]; exact k5 h₁ h₂

/-- Exact moduli-space distance along the vertical geodesic ray on `T^2`: for every `Lambda >= 1`,
`d_M(g_{i / Lambda}, g_i) = (1 / 2) log Lambda`. -/
theorem torus_moduliDist_vertical_ray [ChartedSpace Plane TwoTorus] [IsManifold (𝓡 2) ∞ TwoTorus]
    (M : TorusGeometry) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hτ : 0 < (Complex.I / (Λ : ℂ)).im) (hI : 0 < Complex.I.im) :
    moduliDist M.ori (M.flatMet (Complex.I / (Λ : ℂ)) hτ) (M.flatMet Complex.I hI) =
      (1 / 2) * Real.log Λ := by
  obtain rfl := yr M; obtain ⟨hd, hf⟩ := yl M
  rw [(hd _ _).2, hf, hf, ← vI]; exact wJ hΛ

/-- Bounded-area counterexample on `T^2`: for every `Lambda > 1`, there is a sequence `(g_m)` of
smooth metrics on `TwoTorus` with `1 <= Area(g_m) <= Lambda`, `Area(g_m) -> Lambda`, `0 <= d_{g_m}
- d_{g_i} <= 3 / (m + 5)` (so `d_{g_m} -> d_{g_i}` uniformly), `Ext_{g_m}(a, b) -> Lambda a^2 +
b^2 / Lambda` for all `(a, b)` in `Z^2`, and `liminf d_M(g_m, g_i) >= (1 / 2) log Lambda > 0`
(so neither `d_M(g_m, g_i)` nor `d_T(g_m, g_i)` tends to `0`). -/
theorem torus_bounded_area_disproof [ChartedSpace Plane TwoTorus] [IsManifold (𝓡 2) ∞ TwoTorus]
    (M : TorusGeometry) (hI : 0 < Complex.I.im) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ gSeq : ℕ → RiemannianMetric TwoTorus,
      (∀ m p q, riemannianDist (M.flatMet Complex.I hI) p q ≤ riemannianDist (gSeq m) p q ∧
        riemannianDist (gSeq m) p q ≤
          riemannianDist (M.flatMet Complex.I hI) p q + 3 / ((m + 5 : ℕ) : ℝ)) ∧
      TendstoUniformly (fun m (pq : TwoTorus × TwoTorus) => riemannianDist (gSeq m) pq.1 pq.2)
        (fun pq : TwoTorus × TwoTorus => riemannianDist (M.flatMet Complex.I hI) pq.1 pq.2)
        Filter.atTop ∧
      (∀ m, 1 ≤ torusArea (gSeq m) ∧ torusArea (gSeq m) ≤ Λ) ∧
      Filter.Tendsto (fun m => torusArea (gSeq m)) Filter.atTop (nhds Λ) ∧
      (∀ a b : ℤ, Filter.Tendsto (fun m => torusHomologyExtremalLength (gSeq m) a b)
        Filter.atTop (nhds (Λ * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / Λ))) ∧
      (∀ ε > 0, Filter.Eventually (fun m =>
        (1 / 2) * Real.log Λ - ε ≤ moduliDist M.ori (gSeq m) (M.flatMet Complex.I hI) ∧
        (1 / 2) * Real.log Λ - ε ≤ teichmullerDist M.ori (gSeq m) (M.flatMet Complex.I hI))
        Filter.atTop) ∧
      ¬ Filter.Tendsto (fun m => moduliDist M.ori (gSeq m) (M.flatMet Complex.I hI))
          Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun m => teichmullerDist M.ori (gSeq m) (M.flatMet Complex.I hI))
          Filter.atTop (nhds 0) := by
  obtain rfl := yr M; obtain ⟨hd, hf⟩ := yl M
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩ := wP hΛ
  refine ⟨fun m => zt Λ hΛ.le (m + 5) (by omega), ?_⟩
  simp_rw [hf, ← vI, k7, yd, (hd _ _).1, (hd _ _).2]
  exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩

/-- Sharp area lower semicontinuity, quantitative `(1 / 2) log Lambda` Teichmueller defect bound,
and positive area-convergence continuity theorem on `T^2`: if `d_{g_m} -> d_{g_{tau_0}}` uniformly
and each `g_m` has marked flat conformal parameter `tau_m` in `H`, then `liminf Area(g_m) >=
Area(g_{tau_0})`, any bound `limsup Area(g_m) <= Lambda Area(g_{tau_0})` (`Lambda >= 1`) implies
`limsup d_T(g_m, g_{tau_0}) <= (1 / 2) log Lambda` and `limsup d_H(tau_m, tau_0) <= log Lambda`,
and `Area(g_m) -> Area(g_{tau_0})` implies `d_T -> 0`, `d_M -> 0`, and `tau_m -> tau_0`. -/
theorem torus_area_lsc_and_teichmuller_bound [ChartedSpace Plane TwoTorus]
    [IsManifold (𝓡 2) ∞ TwoTorus] (M : TorusGeometry) {τ₀ : ℂ} (h₀ : 0 < τ₀.im)
    {gSeq : ℕ → RiemannianMetric TwoTorus} {τSeq : ℕ → ℂ} (hτ : ∀ m, 0 < (τSeq m).im)
    (hconf : ∀ m, teichmullerDist M.ori (gSeq m) (M.flatMet (τSeq m) (hτ m)) = 0)
    (hd : TendstoUniformly (fun m (pq : TwoTorus × TwoTorus) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : TwoTorus × TwoTorus => riemannianDist (M.flatMet τ₀ h₀) pq.1 pq.2) Filter.atTop) :
    (∀ ε > 0, Filter.Eventually
      (fun m => torusArea (M.flatMet τ₀ h₀) - ε ≤ torusArea (gSeq m)) Filter.atTop) ∧
    (∀ Λ : ℝ, 1 ≤ Λ →
      (∀ δ > 0, Filter.Eventually
        (fun m => torusArea (gSeq m) ≤ (Λ + δ) * torusArea (M.flatMet τ₀ h₀)) Filter.atTop) →
      ∀ ε > 0, Filter.Eventually (fun m =>
        teichmullerDist M.ori (gSeq m) (M.flatMet τ₀ h₀) ≤ (1 / 2) * Real.log Λ + ε ∧
        hyperbolicDist (τSeq m) τ₀ ≤ Real.log Λ + 2 * ε) Filter.atTop) ∧
    (Filter.Tendsto (fun m => torusArea (gSeq m)) Filter.atTop
        (nhds (torusArea (M.flatMet τ₀ h₀))) →
      Filter.Tendsto (fun m => teichmullerDist M.ori (gSeq m) (M.flatMet τ₀ h₀))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m => moduliDist M.ori (gSeq m) (M.flatMet τ₀ h₀))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto τSeq Filter.atTop (nhds τ₀)) := by
  obtain rfl := yr M; obtain ⟨ho, hf⟩ := yl M
  simp_rw [(ho _ _).1, (ho _ _).2, hf, k7] at hconf hd ⊢
  exact wX h₀ hτ hconf hd

/-- Uniformization-free sharp hyperbolic-ball necessity for limiting extremal-length spectra on
`T^2`: if `d_{g_m} -> d_{g_{tau_0}}` uniformly, `limsup Area(g_m) <= Lambda Area(g_{tau_0})`, and
`Ext_{g_m}(a, b) -> Ext_{g_tau}(a, b)` for all `(a, b)` in `Z^2`, then `1 <= Lambda` and
`d_H(tau, tau_0) <= log Lambda`. -/
theorem torus_extremalLength_limit_necessary [ChartedSpace Plane TwoTorus]
    [IsManifold (𝓡 2) ∞ TwoTorus] (M : TorusGeometry) {τ₀ τ : ℂ} (h₀ : 0 < τ₀.im) (hτ : 0 < τ.im)
    {Λ : ℝ} {gSeq : ℕ → RiemannianMetric TwoTorus}
    (hd : TendstoUniformly (fun m (pq : TwoTorus × TwoTorus) => riemannianDist (gSeq m) pq.1 pq.2)
      (fun pq : TwoTorus × TwoTorus => riemannianDist (M.flatMet τ₀ h₀) pq.1 pq.2) Filter.atTop)
    (harea : ∀ δ > 0, Filter.Eventually
      (fun m => torusArea (gSeq m) ≤ (Λ + δ) * torusArea (M.flatMet τ₀ h₀)) Filter.atTop)
    (hext : ∀ a b : ℤ, Filter.Tendsto (fun m => torusHomologyExtremalLength (gSeq m) a b)
      Filter.atTop (nhds (torusHomologyExtremalLength (M.flatMet τ hτ) a b))) :
    1 ≤ Λ ∧ hyperbolicDist τ τ₀ ≤ Real.log Λ := by
  obtain rfl := yr M; obtain ⟨_, hf⟩ := yl M
  simp_rw [hf, k7, yd] at hd harea hext
  exact kd h₀ hτ hd harea hext

/-- Uniformization-free exact achievability characterization along the vertical geodesic ray on
`T^2`: for every `s >= 1` and real `Lambda`, the extremal-length spectrum of `g_{i / s}` is a limit
of smooth Riemannian metrics `(g_m)` with `d_{g_m} -> d_{g_i}` uniformly and `limsup Area(g_m) <=
Lambda` if and only if `1 <= Lambda` and `d_H(i / s, i) <= log Lambda`. -/
theorem torus_vertical_ray_achievable_iff [ChartedSpace Plane TwoTorus]
    [IsManifold (𝓡 2) ∞ TwoTorus] (M : TorusGeometry) {s : ℝ} (hs : 1 ≤ s) (Λ : ℝ)
    (hτs : 0 < (Complex.I / (s : ℂ)).im) (hI : 0 < Complex.I.im) :
    (∃ gSeq : ℕ → RiemannianMetric TwoTorus,
      TendstoUniformly (fun m (pq : TwoTorus × TwoTorus) => riemannianDist (gSeq m) pq.1 pq.2)
        (fun pq : TwoTorus × TwoTorus => riemannianDist (M.flatMet Complex.I hI) pq.1 pq.2)
        Filter.atTop ∧
      (∀ δ > 0, Filter.Eventually (fun m => torusArea (gSeq m) ≤ Λ + δ) Filter.atTop) ∧
      (∀ a b : ℤ, Filter.Tendsto (fun m => torusHomologyExtremalLength (gSeq m) a b) Filter.atTop
        (nhds (torusHomologyExtremalLength (M.flatMet (Complex.I / (s : ℂ)) hτs) a b)))) ↔
    1 ≤ Λ ∧ hyperbolicDist (Complex.I / (s : ℂ)) Complex.I ≤ Real.log Λ := by
  obtain rfl := yr M; obtain ⟨_, hf⟩ := yl M
  simp_rw [hf, k7, yd, ← vI]
  exact ⟨fun ⟨gs, hd, ha, he⟩ => kd xa hτs
      (by rwa [vI] at hd) (fun δ hδ => by simpa [vG] using ha δ hδ) he,
    (wT hs Λ).mpr⟩

end Mathoverflow247132

end
