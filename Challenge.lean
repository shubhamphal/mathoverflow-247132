module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option maxSynthPendingDepth 3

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
    (∃ D : ℝ, 0 ≤ D ∧ ∀ p q : S, riemannianDist g p q ≤ D) := by
  sorry

/-- On every compact oriented smooth surface `(S, ori)`, `teichmullerDist ori` is a finite
pseudometric on `RiemannianMetric S`. -/
theorem teichmullerDist_pseudometric (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] (ori : Orientation S) :
    (∀ g : RiemannianMetric S, teichmullerDist ori g g = 0) ∧
    (∀ g₁ g₂ : RiemannianMetric S, 0 ≤ teichmullerDist ori g₁ g₂) ∧
    (∀ g₁ g₂ : RiemannianMetric S, teichmullerDist ori g₁ g₂ = teichmullerDist ori g₂ g₁) ∧
    (∀ g₁ g₂ g₃ : RiemannianMetric S,
      teichmullerDist ori g₁ g₃ ≤ teichmullerDist ori g₁ g₂ + teichmullerDist ori g₂ g₃) := by
  sorry

/-- On every compact oriented smooth surface `(S, ori)`, `moduliDist ori` is a finite pseudometric
on `RiemannianMetric S`. -/
theorem moduliDist_pseudometric (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] (ori : Orientation S) :
    (∀ g : RiemannianMetric S, moduliDist ori g g = 0) ∧
    (∀ g₁ g₂ : RiemannianMetric S, 0 ≤ moduliDist ori g₁ g₂) ∧
    (∀ g₁ g₂ : RiemannianMetric S, moduliDist ori g₁ g₂ = moduliDist ori g₂ g₁) ∧
    (∀ g₁ g₂ g₃ : RiemannianMetric S,
      moduliDist ori g₁ g₃ ≤ moduliDist ori g₁ g₂ + moduliDist ori g₂ g₃) := by
  sorry

/-- On every nonempty compact oriented smooth surface `(S, ori)`, the moduli-space distance never
exceeds the Teichmueller distance. -/
theorem moduliDist_le_teichmullerDist (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S] [Nonempty S]
    (ori : Orientation S) (g₁ g₂ : RiemannianMetric S) :
    moduliDist ori g₁ g₂ ≤ teichmullerDist ori g₁ g₂ := by
  sorry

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
    Filter.Tendsto (fun m => moduliDist ori (gSeq m) g) Filter.atTop (nhds 0) := by
  sorry

/-- The standard two-torus `TwoTorus = R^2 / Z^2` is a compact connected Hausdorff space carrying
a smooth `TorusGeometry` structure and having first integral cohomology `H^1(T^2; Z) = Z^2`. -/
theorem exists_torusGeometry :
    T2Space TwoTorus ∧ CompactSpace TwoTorus ∧ ConnectedSpace TwoTorus ∧
      Nonempty (FirstCohomology TwoTorus ≃+ (Fin 2 → ℤ)) ∧
      ∃ (cT : ChartedSpace Plane TwoTorus),
        @IsManifold ℝ _ Plane _ _ Plane _ (𝓡 2) ∞ TwoTorus _ cT ∧ Nonempty (@TorusGeometry cT) := by
  sorry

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
  sorry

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
              Filter.atTop Filter.atTop)) := by
  sorry

/-- Disproof of the primary Teichmueller-space continuity statement. -/
theorem not_teichmuller_continuity : ¬ TeichmullerContinuity := by
  sorry

/-- Disproof of the secondary moduli-space continuity statement. -/
theorem not_moduli_continuity : ¬ ModuliContinuity := by
  sorry

/-- Negative resolution of MathOverflow Question 247132 in both its primary (Teichmueller-space)
and secondary (moduli-space) formulations. -/
theorem mathoverflow_247132 : ¬ (TeichmullerContinuity ∨ ModuliContinuity) := by
  sorry

/-- Exact Teichmueller distance between unit-marked flat metrics on `T^2`: for all `tau_1` and
`tau_2` in `H`, `d_T(g_{tau_1}, g_{tau_2}) = (1 / 2) d_H(tau_1, tau_2)`. -/
theorem torus_teichmullerDist_flat [ChartedSpace Plane TwoTorus] [IsManifold (𝓡 2) ∞ TwoTorus]
    (M : TorusGeometry) {τ₁ τ₂ : ℂ} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) :
    teichmullerDist M.ori (M.flatMet τ₁ h₁) (M.flatMet τ₂ h₂) =
      (1 / 2) * hyperbolicDist τ₁ τ₂ := by
  sorry

/-- Exact moduli-space distance along the vertical geodesic ray on `T^2`: for every `Lambda >= 1`,
`d_M(g_{i / Lambda}, g_i) = (1 / 2) log Lambda`. -/
theorem torus_moduliDist_vertical_ray [ChartedSpace Plane TwoTorus] [IsManifold (𝓡 2) ∞ TwoTorus]
    (M : TorusGeometry) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hτ : 0 < (Complex.I / (Λ : ℂ)).im) (hI : 0 < Complex.I.im) :
    moduliDist M.ori (M.flatMet (Complex.I / (Λ : ℂ)) hτ) (M.flatMet Complex.I hI) =
      (1 / 2) * Real.log Λ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow247132

end
