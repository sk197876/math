(** OpenAI (2026), Lemma 7.1. Compactness and aperture of the initial cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  InnerNormInequalities RealMetricBackground CompactSupportFunctionUP
  NormRegularity.
From Menne2010 Require Import ApproximationStatement.
From OpenAI2026aer Require Import TypicalCylinder FitPatchData FitTestLayers
  BundleCut ChartCutoff InwardSignedWeight CompactPatchTest FitInitialMassNet.

From Federer Require Import InnerCartesianContinuousMaps CurrentEuclideanLinearSmooth.
From Allard Require Import AllardLocalLimitStationary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassCylinder.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K := (cb m 0 75).
Local Notation test := (@aer_fit_initial_test R [the metricType R of X m] K).
Local Notation compact_test Z := (@compactly_supported_continuous_functions R Z).
Local Notation plane := (@menne_3_14_projections R m l T p q).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation int mu0 f I := (is_measure_integral mu0 (real_total_integrand f) I%:E).

Variables (a : X n) (U : set (X n)).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cylinder := (@aer_cylinder R m l a p q).
Local Notation cut C := (@allard_local_base_cut R n m U V C).
Local Notation C s := (cylinder (512*s)).
Local Notation hor := (fun z : X n => p (z-a)).
Local Notation ver := (fun z : X n => q (z-a)).
Local Notation cone s := (forall z, measure_support mu z -> C s z ->
  N l (ver z) <= N m (hor z)).

Hypothesis proj : plane.

(** Source for [aer_fit_initial_cylinder]: blueprint eq:ce:cone.
    The two component bounds give an ambient ball of
    twice the radius. *)
Lemma aer_fit_initial_cylinder r :
  cylinder r `<=` cb n a (r+r).
Proof.
move=> z [h v]; rewrite /metric_closed_ball /= (metric_sym a) inner_metric_distanceE.
exact (le_trans (@aer_horizontal_distance R m l a p q T proj z) (lerD h v)).
Qed.

(** Source for [aer_fit_initial_compact]: blueprint eq:ce:cone.
    Use the two projections to express the cylinder as
    an intersection of closed inverse images. *)
Lemma aer_fit_initial_compact r : compact (cylinder r).
Proof.
have pre d (F : Hom (E n) (E d)) :
    closed [set x : X n | N d (F (x-a)) <= r].
  have cf := @inner_bounded_linear_continuous R (E n) (E d) _ _ (IP n) (IP d) F
    (@current_euclidean_linear_bounded R n d F).
  have op0 := @open_comp (X n) (X d) F (~` cb d (F a) r)
    (fun x _ => cf x)
    (closed_openC (@metric_closed_ball_closed R (X d) (F a) r)).
  have op1 : open (~` (F @^-1` cb d (F a) r : set (X n))) := op0.
  have cl := open_closedC op1; rewrite setCK in cl.
  have eq : [set x : X n | N d (F (x-a)) <= r] =
      (F @^-1` cb d (F a) r : set (X n)).
    apply/seteqP; split=> x; rewrite /preimage /metric_closed_ball /=
      (metric_sym (F a : X d)) inner_metric_distanceE (linB (hom_linear F)) //.
  by rewrite eq.
exact (subclosed_compact (closedI (pre _ p) (pre _ q))
  (@euclidean_closed_metric_ball_compact R n a (r+r))
  (@aer_fit_initial_cylinder r)).
Qed.

Variables (h : X n -> line) (f : X m -> R) (s : R).
Hypothesis sp : 0 < s.

(** Source for [aer_fit_initial_outside]: blueprint eq:ce:cone.
    Both projections are contractions. Therefore the cutoff
    vanishes off the cylinder. *)
Lemma aer_fit_initial_outside :
  (forall z, 150+1 <= N n z -> h z = 0) ->
  forall z, ~ C s z -> h (s^-1 *: (z-a)) = 0.
Proof.
move=> outer z out; apply: outer.
have tp : 0 < s^-1 by rewrite invr_gt0.
rewrite inner_normZ (gtr0_norm tp) mulrC ler_pdivlMr //.
rewrite leNgt; apply/negP=> small; apply: out.
have le : N n (z-a) <= 512*s.
  apply: le_trans (ltW small) _; by rewrite (ler_pM2r sp) natr1 ler_nat.
have [first second] := menne_projection_contract proj (z-a).
exact (conj (le_trans first le) (le_trans second le)).
Qed.

(** Source for [aer_fit_initial_inside]: blueprint eq:ce:cone.
    On the support the cutoff equals one wherever
    the horizontal test is nonzero. *)
Lemma aer_fit_initial_inside :
  (forall z, N n z <= 150 -> h z = 1) -> test f -> cone s ->
  forall z, measure_support mu z -> C s z ->
    h (s^-1 *: (z-a)) * f (p (s^-1 *: (z-a))) = f (s^-1 *: hor z).
Proof.
move=> inner [_ _ off] incl z supp cz.
have tp : 0 < s^-1 by rewrite invr_gt0.
rewrite (linZ (hom_linear p)).
case: (pselect (K (s^-1 *: hor z)))=> small; last by rewrite off // mulr0.
rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN
  inner_normZ (gtr0_norm tp) mulrC ler_pdivrMr // in small.
have le : N n (s^-1 *: (z-a)) <= 150.
  rewrite inner_normZ (gtr0_norm tp) mulrC ler_pdivrMr //.
  apply: le_trans (@aer_horizontal_distance R m l a p q T proj z) _.
  have hq := incl z supp cz.
  apply: le_trans (lerD small (le_trans hq small)) _.
  by rewrite -mulrDl -natrD.
by rewrite (inner _ le) mul1r.
Qed.
End FitInitialMassCylinder.
