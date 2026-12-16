(** OpenAI (2026), Lemma 7.1. The limit integral on the horizontal plane. *)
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
From Federer Require Import EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanHausdorffLebesgue HausdorffIsometricEmbedding OrthogonalMaps
  AdjointCriteria MeasurePushforward MeasureScaleIntegral.
From Allard Require Import AllardWeakTopology AllardPlaneCarrier AllardSetVarifold.
From OpenAI2026aer Require Import PlaneTangent RealIntegrals FitInitialMassTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassPlane.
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

(** Source for [aer_fit_initial_lebesgue]: blueprint eq:ce:typical.
    The base has its full dimension. *)
Lemma aer_fit_initial_lebesgue (f : X m -> R) :
  test f -> int HT f (radon_value HT f).
Proof.
move=> ok.
have same : HT = @euclidean_lebesgue_measure R m.
  by apply: funext=> A; exact (@euclidean_hausdorff_spherical_lebesgue R m A).1.
rewrite same.
exact (@radon_value_integral R (X m) _ (@euclidean_lebesgue_is_measure R m)
  (@euclidean_lebesgue_radon R m) f (@aer_fit_initial_base_test R m f ok)).
Qed.

Variable Q : nat.
Local Notation TV := (@aer_plane_varifold R n m T Q%:R).
Local Notation carrier := [set x : X n | (set_val T : Hom (E n) (E n)) x = x].
Local Notation HN := (@hausdorff_measure R (X n) m).

(** Source for [aer_fit_initial_plane_image]: blueprint eq:ce:typical.
    Use the isometric injection adjoint to p as coordinates
    on the plane. The image identity holds on all sets. *)
Lemma aer_fit_initial_plane_image :
  (0 < m)%N -> plane -> exists j : Hom (E m) (E n),
  [ /\ cancel j p, forall x, N n (j x) = N m x &
    TV = measure_scale Q%:R
      (measure_pushforward (fun x : X m => ((j x,T) : GB)) HT) ].
Proof.
move=> mp [j [i [[ortho adj] _ onto _]]].
have cancel0 : cancel j p := (orthogonal_iff_adjoint_left_inverse (IP m) adj).1 ortho.
have norm0 : forall x, N n (j x) = N m x := orthogonal_map_norm (IP m) (IP n) ortho.
have iso (x y : X m) : mdist (j x : X n) (j y) = mdist x y.
  by rewrite !inner_metric_distanceE -(linB (hom_linear j)) norm0.
have image : measure_restrict HN carrier =
    measure_pushforward (fun x : X m => (j x : X n)) HT.
  apply: funext=> A; rewrite /measure_restrict /measure_pushforward.
  rewrite -(@hausdorff_isometric_embedding_invariance R [the metricType R of X m]
    [the metricType R of X n] j p cancel0 iso m (j @^-1` A)).
  congr (HN _); apply/seteqP; split.
  - move=> z [hz az]; have [x _ eqn] := (onto z).1 hz.
    exists x; last exact eqn.
    by change (A (j x)); rewrite eqn.
  move=> z [x hx <-]; split=> //.
  by apply/(onto _); exists x.
exists j; split=> //.
have rect := @allard_plane_carrier_rectifiable R n m T mp.
have graph := @allard_plane_varifold_graph R n m T carrier rect (subset_refl _).
rewrite image in graph.
apply: funext=> A; by rewrite /aer_plane_varifold graph.
Qed.

Variables (h : X n -> line) (f : X m -> R).
Local Notation phi := (fun z : GB => h z.1*f (p z.1)).

(** Source for [aer_fit_initial_plane]: blueprint eq:ce:typical.
    The cutoff is one throughout the support of the
    horizontal test on the plane. *)
Theorem aer_fit_initial_plane :
  (0 < m)%N -> (0 < Q)%N -> plane ->
  (forall x, N n x <= 150 -> h x = 1) -> test f ->
  radon_value TV phi = Q%:R * radon_value HT f.
Proof.
move=> mp qp proj inside ok.
have [j [cancel0 norm0 image]] := aer_fit_initial_plane_image mp proj.
have [_ _ off] := ok.
pose b := fun x : X m => ((j x,T) : GB).
have same : (fun x => phi (b x)) = f.
  apply: funext=> x; rewrite /b /= cancel0.
  case: (leP (N m x) 150)=> lx.
  - by rewrite inside ?norm0 // mul1r.
  have nx : ~ K x.
    rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN=> low.
    have hi := le_trans low (ltac:(by rewrite ler_nat) : (75:R) <= 150).
    by move: lx; rewrite ltNge hi.
  by rewrite (off x nx) mulr0.
have mm := @hausdorff_measure_is_measure R [the metricType R of X m] m.
have iv := @aer_real_pushforward R (X m) HT mm GB b phi (radon_value HT f).
rewrite same in iv.
have qpos : 0 < (Q%:R:R) by rewrite ltr0n.
apply: radon_valueP; rewrite image EFinM.
exact (@measure_scale_integral R GB _ (measure_pushforward_is_measure b mm) Q%:R qpos
  _ _ (iv (@aer_fit_initial_lebesgue f ok))).
Qed.
End FitInitialMassPlane.
