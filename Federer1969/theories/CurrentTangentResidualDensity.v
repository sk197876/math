(** Federer (1969), 4.3.17(1), pp. 457–458. The actual density
    of a rectifiable error controls the Hausdorff measure of its
    exceptional set in the tangent blow-up argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric InnerOwnNormTopology HilbertFormCompactness CurrentSpaces
  CurrentIntegrationCriterion CurrentMassSealed IntegralCurrentClassesUP
  RectifiableCurrentBasic CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation
  NuRepresentativeMetricDensity MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic BorelRegularMeasureUP RadonBorelRegularity
  FiniteUpperDensityHausdorffBound HausdorffMeasure MetricDensities
  PartialFunctionUP
  AdmissibleDeformationRectifiableRestriction MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentResidualDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Mass := (@CurrentMass.value R h2 n m Full hFull).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation HN := (@hausdorff_measure R XT m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation mu :=
  (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT).

(** Source for [current_tangent_positive_density_hausdorff_bound]:
    the exceptional set in the proof of 4.3.17(1), p. 458, has
    Hausdorff measure controlled by M(T), by the integer amplitude
    of 4.1.28 and the density estimate of 2.10.19(3), p. 181. *)
Lemma current_tangent_positive_density_hausdorff_bound (hm : (0 < m)%N) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  (H [set x | 0 < @upper_metric_density R XT m mu x] <= 2%:E * Mass T)%E.
Proof.
move=> hR.
pose P := [set x | 0 < @upper_metric_density R XT m mu x]%E.
pose Q := [set x | (1 / 2 : R)%:E < @upper_metric_density R XT m mu x]%E.
have hH := @hausdorff_measure_is_measure R IT m.
have hMu := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
have hRad := @current_compact_open_ambient_variation_radon R h2 n m
  Full hFull T hT (rectifiable_current_compact_support hR).
have [K hK] := hR.
have eMass : mu setT = Mass T := current_open_ambient_variation_total hT.
have hFin : (mu setT < +oo)%E.
  rewrite eMass; exact: rectifiable_current_finite_mass hK.
have [B [a [_ [_ [_ [_ hDensity]]]]]] :=
  @nu_rectifiable_positive_integer_amplitude R h2 n m Full hFull hm T hT hR.
have hExc : H (P `\` Q) = 0%E.
  apply: (measure_null_subset hH _ hDensity)=> x [hx hq] hp.
  have /= [e _] := (metric_density_graph _ _ _ _).1 hp.
  move: hx hq; rewrite /P /Q /= e !lte_fin => hx hq.
  have ha : (0 < a x)%N by move: hx; rewrite ltr0n.
  have ha1 : ((1 : nat)%:R : R) <= (a x)%:R by rewrite ler_nat.
  have hs : (1 / 2 : R) < 1 by lra.
  exact: hq (lt_le_trans hs ha1).
have hBound := @finite_upper_density_hausdorff_bound R XT m mu Q (1 / 2)
  hMu (radon_borel_regular hMu hRad) hFin ltac:(by lra) (fun x hx => hx).
have eH : HN Q = H Q := @inner_own_norm_hausdorff R X
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m Q.
have eTwo : ((1 / 2 : R)^-1) = 2 by rewrite div1r invrK.
rewrite eH eTwo in hBound.
have hCover : P `<=` Q `|` (P `\` Q).
  move=> x hx; have [hq|hq] := pselect (Q x); by [left|right; split].
have hPQ := @measure_binary_cover R IT H hH P Q (P `\` Q) hCover.
rewrite hExc adde0 in hPQ.
apply: le_trans hPQ (le_trans hBound _).
rewrite -eMass.
apply: lee_wpmul2l; first by rewrite lee_fin ler0n.
exact: (@measure_mono R XT mu hMu Q setT (subsetT Q)).
Qed.
End CurrentTangentResidualDensity.
