(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    the objects in the statement of 3.6 (lem:sphere), second part: the
    sphere ∂U(0, ρ) = {x : |x| = ρ} of R^n, the measure H^{n-1} of
    Federer 2.10.2, p. 171, the linear functional
      β_ρ(g) = ∫_{∂U(0,ρ)} |Du(x)|^{n-2} g(v(x)) • Du(x)(|x|^{-1} x)
                 dH^{n-1} x
    as the upper integral of Federer 2.4.2, p. 81 (the same convention
    as for Σ_ρ and τ_ρ in HsysPushBounds.v), and the conjunction of the
    four properties asserted of the map v in 3.6:
      v is continuous on ∂U(0, ρ),
      u(x) = v(x) for H^{n-1} almost all x ∈ ∂U(0, ρ),
      ∫_{∂U(0,ρ)} |Du|^n dH^{n-1} < ∞, and
      Σ_ρ(Dg) = τ_ρ(g) + β_ρ(g) whenever g ∈ C^1_c(R^{n+1}, R^{n+1}).
    The map v is a map of R^n into R^{n+1}; only its values on the sphere
    enter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts EuclideanLebesgueDimensions
  ExtendedRealOrderTopology PartialFunctionUP MeasureUP MeasureBasic
  MeasureSplit MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality MeasureUpperAlmostEquality
  CharacteristicFunctionUP MeasureCharacteristicIntegral
  SummableRealFunctionUP HausdorffMeasure.
From Kolasinski2026 Require Import HsysNotation HsysPushSetting
  HsysPushBounds HsysC1c.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ZeroIntegral.
Variables (R : realType) (T : choiceType).

(** Source for [hsys_zero_integral]: Federer 2.4.2, p. 81, and 2.4.4:
    the integral of the zero function is 0, as the integral of the
    characteristic function of the empty set (Federer 2.2.14, p. 70). *)
Lemma hsys_zero_integral (mu : set T -> \bar R) : is_measure mu ->
  is_measure_integral mu (real_total_integrand (fun _ : T => 0)) 0%:E.
Proof.
move=> hm.
have hc : is_characteristic_function (@set0 T)
    (fun _ : T => (0 : real_line_metric R)) by split.
have := measure_characteristic_integral hm hc (measure_measurable_empty hm).
by rewrite (measure_empty hm).
Qed.

(** Source for [hsys_upper_integral_vanish]: Federer 2.4.10, p. 85: if
    f(x) = 0 for μ almost all x, then the upper integral of f is 0. *)
Lemma hsys_upper_integral_vanish (mu : set T -> \bar R) (f : T -> R) :
  is_measure mu -> measure_almost_everywhere mu [set x | f x = 0] ->
  fine (measure_upper_integral mu (real_total_integrand f)) = 0.
Proof.
move=> hm; rewrite /measure_almost_everywhere => hf.
apply: hsys_upper_integral_value.
apply: (measure_integral_almost_equal hm (hsys_zero_integral hm)).
rewrite /measure_almost_equal /measure_almost_everywhere.
apply: (measure_null_subset hm _ hf) => x hx hfx.
apply: hx; exists 0%:E.
by split; apply/real_total_integrand_graph; rewrite ?hfx.
Qed.

End ZeroIntegral.

Section SphereValues.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HM := (@hausdorff_measure R T (n - 1)).

(** Source for [hsys_sphere]: Kolasiński (2026), 3.6, the sphere
    ∂U(0, ρ) = {x ∈ R^n : |x| = ρ}. *)
Definition hsys_sphere (rho : R) : set X := [set x | NX x = rho].

(** Source for [hsys_beta_value]: Kolasiński (2026), 3.6,
    β_ρ(g) = ∫_{∂U(0,ρ)} |Du(x)|^{n-2} g(v(x)) • Du(x)(|x|^{-1} x)
    dH^{n-1} x, as the upper integral of Federer 2.4.2, p. 81, with
    respect to H^{n-1} restricted to ∂U(0, ρ) (Federer 2.10.2, p. 171,
    and 2.1.2, p. 54). *)
Definition hsys_beta_value (Du : X -> Hom X Z) (v : X -> Z) (rho : R)
    (g : Z -> Z) : R :=
  fine (measure_upper_integral (measure_restrict HM (hsys_sphere rho))
    (real_total_integrand (fun x =>
      hsys_hom_norm (Du x) ^+ (n - 2) *
        dotZ (g (v x)) (Du x ((NX x)^-1 *: x))))).

(** Source for [hsys_sphere_trace]: Kolasiński (2026), 3.6, second part:
    v is continuous on ∂U(0, ρ), u(x) = v(x) for H^{n-1} almost all
    x ∈ ∂U(0, ρ), ∫_{∂U(0,ρ)} |Du|^n dH^{n-1} < ∞, and 3.6(sphere)
    Σ_ρ(Dg) = τ_ρ(g) + β_ρ(g) whenever g ∈ C^1_c(R^{n+1}, R^{n+1}). *)
Definition hsys_sphere_trace (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z)
    (rho : R) (v : X -> Z) : Prop :=
  [/\ {within (hsys_sphere rho : set T), continuous (v : T -> TZ)},
    measure_almost_everywhere_on HM (hsys_sphere rho) [set x | u x = v x],
    (measure_upper_integral (measure_restrict HM (hsys_sphere rho))
      (real_total_integrand (fun x => (hsys_hom_norm (Du x) ^+ n)%R)) <
        +oo)%E &
    forall (g : Z -> Z) (Dg : Z -> Hom Z Z), hsys_C1c g Dg ->
      hsys_Sigma_value u Du rho Dg =
        hsys_tau_value H u Du rho g + hsys_beta_value Du v rho g].

(** Source for [hsys_beta_vanish]: Kolasiński (2026), 3.8: if
    g(v(x)) = 0 for x ∈ ∂U(0, ρ), then β_ρ(g) = 0. *)
Lemma hsys_beta_vanish (Du : X -> Hom X Z) (v : X -> Z) (rho : R)
    (g : Z -> Z) :
  (forall x, hsys_sphere rho x -> g (v x) = 0) ->
  hsys_beta_value Du v rho g = 0.
Proof.
move=> hg; apply: hsys_upper_integral_vanish.
  apply: measure_restrict_is_measure; exact: hausdorff_measure_is_measure.
rewrite /measure_almost_everywhere /measure_restrict.
have -> : (hsys_sphere rho : set T) `&` ~` [set x : T |
    hsys_hom_norm (Du x) ^+ (n - 2) *
      dotZ (g (v x)) (Du x ((NX x)^-1 *: x)) = 0] = set0.
  apply/seteqP; split=> // x [hx /=]; apply.
  rewrite hg // /euclidean_inner_product big1 ?mulr0 // => i _.
  by rewrite ffunE mul0r.
apply: measure_empty; exact: hausdorff_measure_is_measure.
Qed.

End SphereValues.
