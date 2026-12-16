(** OpenAI (2026), proof of Proposition 4.3.
    The enlarged cells and their normal frames. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate ChartVariation InwardAverage InwardRecentre
  InwardAffine InwardRecentreMass InwardOpenChart.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP MeasureRestriction.
From OpenAI2026aer Require Import InwardShiftedVariation InwardHigher InwardSignedCentre
  InwardVerticalSigned InwardOpenSurface InwardOpenVarifold InwardOpenMeasure
  InwardOpenSigned ChartRestriction.
From Federer Require Import NormalConeUP TangentConeUP.
From OpenAI2026aer Require Import InwardCellCharts.
From Federer Require Import InnerNormInequalities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallRoom.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle A := (@metric_subset R GB (pt @^-1` A)).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Variable x : Y.
Variable r : R.
Let h := r/64.
Local Notation D := (ob x (2*r)).
Local Notation K := (cb x (3*r/2)).
Hypothesis rp : 0 < r.

(** Source for [aer_contact_small_room]: blueprint
    ct:separated, before eq:ct:group-budget. All the
    twentyfold enlarged cells lie inside a single compact
    subball of the open base of the restriction. *)
Lemma aer_contact_small_room :
    [ /\ 0 < h, 5*h <= r, K `<=` D,
      D `<=` cb x (4*r) &
      forall y, mdist x y <= r -> cb y (4*(5*h)) `<=` K ].
Proof.
have pos := rp.
split.
- by rewrite /h; lra.
- by rewrite /h; lra.
- by move=> y hy; apply: (le_lt_trans hy); lra.
- by move=> y hy; apply: (le_trans (ltW hy)); lra.
move=> y close z near.
have tri := metric_triangle x y z.
apply: (le_trans tri); apply: (le_trans (lerD close near)).
by rewrite /h; lra.
Qed.

(** Source for [aer_contact_small_lift_room]: blueprint
    eq:ct:group-budget-sum. Each normalised test vanishes
    outside that same compact subball. *)
Lemma aer_contact_small_lift_room y (f : Y -> R) :
    mdist x y <= r -> aer_inward_signed_weight y h f ->
    forall z, ~ K z -> f z = 0.
Proof.
move=> near test z out; apply: (aer_inward_signed_zero test).
rewrite leNgt; apply/negP=> hit; apply: out.
have [hp _ _ _ room] := aer_contact_small_room.
by apply: (room y near); apply: (le_trans (ltW hit)); lra.
Qed.

(** Source for [aer_contact_small_radial]: blueprint
    eq:ct:group-budget. Use the radius bound in the original
    chart when choosing the change of coordinates at a cell. *)
Lemma aer_contact_small_radial y (s : R) :
    NT x + r <= s -> mdist x y <= r -> NT y <= s.
Proof.
move=> room near.
have tri := inner_norm_triangle hA (y-x) x.
rewrite subrK in tri.
rewrite metric_sym inner_metric_distanceE in near.
by apply: (le_trans tri); rewrite addrC; exact (le_trans (lerD (lexx _) near) room).
Qed.

Variables (S W : set X) (Q : set Y) (psi : T -> E) (M0 : T -> Hom T E).
Local Notation base := (S `&` W).
Local Notation charts S Q := (@aer_inward_signed_charts R n m S Q psi M0).

(** Source for [aer_contact_small_charts]: blueprint
    eq:ct:child-parameter. On the open part of the old
    reference manifold each normal plane is unchanged. *)
Theorem aer_contact_small_charts (j : nat) (k s : R) :
    open W -> K `<=` Q -> psi @` K `<=` base ->
    charts S Q j k s -> charts base K j k s.
Proof.
move=> ow sub inside frames z l nz lp room.
have [I [G [ci iso diff [Z [DZ [smooth field ran orth bound]]]]]] :=
  frames z l nz lp (subset_trans room sub).
exists I,G; split=> //.
exists Z,DZ; split=> // y by0.
have [_ _ _ _ into] := @aer_inward_shifted_ball R m z I G l ci lp.
have hit : base (psi (aer_inward_affine z I y)).
  by apply: inside; exists (aer_inward_affine z I y)=> //; exact (room _ (into _ by0)).
have same := @aer_inward_open_tangent R n S W ow _ hit.2.
by rewrite (ran _ by0) /inner_normal_cone same.
Qed.
End SmallRoom.
