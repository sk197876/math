(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Pulling back both gradients by the spherical chart and transforming
    the two-form preserve the original signed energy integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom SymmetricForms EllipticSystemForms EuclideanLebesgueDimensions
  HilbertFormCompactness NormDifferentialUP NormDifferentialChain
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity
  BallBoundaryChartLipschitz BallBoundaryChartImage BoundaryFlatteningForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartEnergy.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Variable D : X -> Hom X X.
Hypothesis hD : forall x, U x -> has_norm_differential NX NX U chart x (D x).
Hypothesis hInverse : forall x, U x -> cancel (D (chart x)) (D x).

Definition giusti_8_5_chart_gradient (P : X -> H) x := hom_comp (P (chart x)) (D x).

Lemma giusti_8_5_chart_gradient_differential (V : set X) (u : X -> Y) (P : X -> H) x :
  U x -> has_norm_differential NX NY V u (chart x) (P (chart x)) ->
  has_norm_differential NX NY (fun y => U y /\ V (chart y)) (fun y => u (chart y)) x
    (giusti_8_5_chart_gradient P x).
Proof.
move=> hx hd.
rewrite /giusti_8_5_chart_gradient.
exact (@norm_differential_chain R X X Y NX NX NY hNX hNX hNY U V chart u x
  (D x) (P (chart x)) (@hD x hx) hd).
Qed.

Variable A : X -> S_m H R^o 2.
Definition giusti_8_5_chart_coefficient x := giusti_8_5_transformed_form (A (chart x)) (D (chart x)) 1.

Lemma giusti_8_5_chart_energy_pair (P Q : X -> H) x :
  U x -> elliptic_form_value (giusti_8_5_chart_coefficient x)
    (giusti_8_5_chart_gradient P x) (giusti_8_5_chart_gradient Q x) =
  elliptic_form_value (A (chart x)) (P (chart x)) (Q (chart x)).
Proof.
move=> hx.
have hEq R0 : hom_comp (giusti_8_5_chart_gradient R0 x) (D (chart x)) = R0 (chart x).
  apply: hom_ext=> v.
  by rewrite /giusti_8_5_chart_gradient !hom_compE (@hInverse x hx v).
by rewrite /giusti_8_5_chart_coefficient giusti_8_5_transformed_formE !hEq mul1r.
Qed.

Theorem giusti_10_3_chart_energy_integral (B : set E) (P Q : X -> H) a :
  B `<=` small -> B `<=` U ->
  (is_measure_integral (measure_restrict Leb B)
    (real_total_integrand (fun x => elliptic_form_value (giusti_8_5_chart_coefficient x)
      (giusti_8_5_chart_gradient P x) (giusti_8_5_chart_gradient Q x))) a <->
   is_measure_integral (measure_restrict Leb (chart @` B))
    (real_total_integrand (fun y => elliptic_form_value (A y) (P y) (Q y))) a).
Proof.
move=> hB hBU.
pose mu := measure_restrict Leb B.
have hMu := measure_restrict_is_measure hLeb B.
pose g y := elliptic_form_value (A y) (P y) (Q y).
pose f x := elliptic_form_value (giusti_8_5_chart_coefficient x)
  (giusti_8_5_chart_gradient P x) (giusti_8_5_chart_gradient Q x).
have hAE : measure_almost_everywhere mu B.
  change (Leb (B `&` ~` B) = 0%E).
  by rewrite setICr (measure_empty hLeb).
have hEqual : measure_almost_equal mu (real_total_integrand f)
    (real_total_integrand (fun x => g (chart x))).
  apply: (@measure_almost_everywhere_mono R E mu hMu _ _ _ hAE)=> x hx.
  exists (f x)%:E; rewrite !real_total_integrand_graph; split=> //.
  by rewrite /f /g (giusti_8_5_chart_energy_pair P Q (hBU x hx)).
have hIff := @giusti_8_5_ball_chart_change_of_variables R n r hr B g a hB.
split.
- move=> hi; exact: hIff.1 (measure_integral_almost_equal hMu hi hEqual).
move=> hi; exact: (measure_integral_almost_equal hMu (hIff.2 hi) (measure_almost_equal_sym hEqual)).
Qed.
End BoundaryChartEnergy.
