(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Local constancy and minimality before the increase of regularity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP NormMetric TangentConeUP EuclideanSubmanifoldUP
  NormCoordinateSystemUP NormRegularity NormClassOneUP NormDifferentialUP FiniteCoordinates
  InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  EuclideanHomOperator EuclideanLinearJacobian HomInner NormRegularityOperations
  ContinuousOperatorUP EuclideanLebesgueDimensions HomInnerCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement BorelFamilyBasic
  PartialFunctionUP PartialFunctionBasic MetricSubsetBackground RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ChartCoordinates ChartIntegral CoordinateGradient
  ContainedWeight ChartConstancy ChartPatch.
From Federer Require Import NormOpenPreimage CompactLipschitzImageOrientation
  MeasureRectifiableSubset RectifiableSetUP EuclideanHausdorffLebesgue
  ClassOneDomainNullImage MetricDensities CurrentTangentDensityScale
  MeasureSupportLaws MeasureSupportUP.
From Allard Require Import AllardRectifiableVarifolds AllardRectifiableDensity AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardSetVarifold.
From OpenAI2026aer Require Import ContainedMinimality.
From Federer Require Import CriticalManifoldClassLaws SubmanifoldStraighteningLocalAgreement
  FiniteInnerSmoothSubmanifoldUP SubmanifoldStraighteningCoordinates NormBoundedLinearTopology
  NormOpenDomainLaws NormConvexConnected InnerConvex
  NormLinearDomainLaws NormClassZeroTopology SubmanifoldChartsUP MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP.
From OpenAI2026aer Require Import RegularityStatement Minimality.
From OpenAI2026aer Require Import PatchMultiplicity ChartRestriction.

From Federer Require Import NormDiffeomorphismUP NormDiffeomorphismSourceRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SurfaceConstancy.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R X m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).

Hypothesis stationary : @allard_local_total_first_variation R n m U V U = 0%E.
Variables (O S : set X) (p : X).
Hypotheses (oo : open O) (ou' : O `<=` U)
  (carried : O `&` measure_support mu `<=` S) (op : O p) (sp : measure_support mu p).
Local Notation mean := (@allard_is_finite_mean_curvature R n m).
Local Notation manifold k := (@is_euclidean_submanifold R n m k).
Local Notation v := (@set_varifold R n m).

(** Source for [aer_surface_constancy]: blueprint ce:constancy.
    The integer multiplicity, the equality of varifolds and the
    vanishing of the mean curvature hold on the same neighbourhood. *)
Theorem aer_surface_constancy :
  manifold 3%N S ->
  exists (W : set X) (q : nat),
    [ /\ open W /\ W p /\ W `<=` O, W `&` measure_support mu = S `&` W,
      (0 < q)%N, forall y, (S `&` W) y -> mean (S `&` W) y 0 &
      forall A : set L, A `<=` pos @^-1` W ->
        V A = ((q%:R : R)%:E * v (S `&` W) (inc @` A))%E ].
Proof.
move=> high.
have surface := critical_submanifold_lower_class (leqnSn 2) high.
have ps := @carried p (conj op sp).
have [W [A [phi [psi [ow wp wo chart]]]]] := aer_chart_in_open surface ps oo op.
have [C [M [_ cm dc dm]]] := aer_chart_derivatives chart.
have ap := norm_coordinate_forward_range chart wp.
have [P [B [cp [pa [ob connectedB bz bp]]]]] :=
  aer_chart_ball (norm_class_continuous (norm_coordinate_class_backward chart) ap).1.
have wu := subset_trans wo ou'.
have sub : W `&` measure_support mu `<=` S.
  by move=> y [wy sy]; apply: carried; split=> //; exact: wo.
pose W0 := W `&` (phi @^-1` B).
pose M0 := psi @` B.
have [ow0 w0w w0p patch _] := aer_chart_patch chart pa ob bz bp.
rewrite (norm_coordinate_base_inverse chart ps wp) in w0p.
have [c [c0 law]] := aer_chart_patch_mass chart cm dc dm surface mn ou integral ow wu sub
  stationary cp pa ob connectedB bz bp.
have rect := aer_chart_patch_rectifiable chart dm cp pa ob bz bp.
have [q [q0 eqn]] := aer_patch_multiplicity ou integral ow0 w0p sp rect c0 law.
have mw : M0 `<=` W0 by rewrite /M0 patch; exact: subIsetr.
have support := aer_patch_support ou integral ow0 w0p sp rect c0 law mw
  (fun G0 y og gy my => aer_chart_patch_positive chart pa ob bp og gy my).
have sub0 : W0 `&` measure_support mu `<=` M0.
  move=> y [hy sy]; rewrite /M0 patch; split=> //.
  by apply: sub; split=> //; exact: w0w.
have hs : manifold 3%N M0 by rewrite /M0 patch; exact: aer_open_submanifold high ow0.
have ms := critical_submanifold_lower_class (leqnSn 2) hs.
have w0u := subset_trans w0w wu.
exists W0,q; rewrite -patch; split=> //.
- by split=> //; split=> //; exact: subset_trans w0w wo.
- apply/seteqP; split; first exact sub0.
  by move=> y my; split; [exact: mw|exact: support].
- move=> y my.
  exact: (aer_contained_minimality ms mn ou integral ow0 w0u sub0 stationary hs
    (mw _ my) (support _ my)).
move=> A0 aw; rewrite -eqn.
exact: (aer_contained_varifold ms mn ou integral ow0 w0u sub0 (@subset_refl X M0) rect law aw).
Qed.

(** Source for [aer_open_smooth_submanifold]: blueprint ce:constancy,
    last sentence. In the restriction of a smooth straightening the
    two domains and the two maps are independent of the order. *)
Lemma aer_open_smooth_submanifold (W : set X) :
  @is_euclidean_smooth_submanifold R n m S -> open W ->
  @is_euclidean_smooth_submanifold R n m (S `&` W).
Proof.
move=> smooth ow x [sx wx].
have [T [C [f [g [Z chart]]]]] := smooth x sx.
pose A := T `&` W.
pose B := C `&` (g @^-1` A).
exists A,B,f,g,Z=> k; have [tx dif image] := chart k.
have inside y (ay : A y) : norm_domain_interior N A y.
  have ct := norm_class_continuous (norm_diffeomorphism_forward_class dif).
  exact (norm_domain_intersection_interior (@ct y ay.1).1
    ((norm_domain_interior_neighbourhood GN W y).2 ((inner_norm_openP hB W).1 ow y ay.2))).
have ax : A x := conj (norm_domain_interior_member GN tx) wx.
have local_dif := @norm_diffeomorphism_source_restriction R E E N N GN GN
  T A C f g k dif (@subIsetl _ _ _) inside.
constructor; [exact (inside _ ax)|exact local_dif|].
apply/seteqP; split.
- move=> _ [y [[sy _] ay] <-]; split.
  + have fy : (f @` (S `&` T)) (f y) by exists y=> //; exact: conj sy ay.1.
    by rewrite image in fy; exact fy.1.
  exact (@norm_diffeomorphism_maps R E E N N GN GN A B f g k local_dif y ay).
move=> z [hz [cz az]].
have fz : (f @` (S `&` T)) z by rewrite image; split.
have [y [sy ty] fy] := fz.
have gy : g z = y by rewrite -fy; exact: (@norm_diffeomorphism_left_inverse R E E N N GN GN
  T C f g k dif y ty).
rewrite /preimage /= gy in az.
by exists y=> //; split=> //; exact: conj sy az.2.
Qed.
(** Source for [aer_smooth_support_regular]: blueprint ce:constancy
    and the introduction. On a smooth surface the preceding result
    gives the stated definition of a regular point. *)
Theorem aer_smooth_support_regular :
  @is_euclidean_smooth_submanifold R n m S -> @aer_regular_points R n m U V p.
Proof.
move=> smooth.
have [W [q [[ow [wp wo]] _ q0 zero rep]]] :=
  aer_surface_constancy (euclidean_smooth_submanifold_class smooth 3%N).
have ps := @carried p (conj op sp).
split; first exact: ou'.
split=> //; exists W,(S `&` W),q; split=> //.
- by split=> //; exact: subset_trans wo ou'.
apply/aer_minimality_iff; split=> //.
exact: (aer_open_smooth_submanifold smooth ow).
Qed.
End SurfaceConstancy.
