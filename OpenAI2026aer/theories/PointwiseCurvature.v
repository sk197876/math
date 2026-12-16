(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    The displacement and the pointwise curvature bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance TubeMoments ProjectionMass.
From mathcomp Require Import ring lra.
From Federer Require Import FiniteCoordinates HomInner HomInnerCoordinates
  InnerNormedTopology EuclideanSubmanifoldUP MeasureBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import RadialWeights TangentTensor TensorDerivative
  RelativeDerivative MeanField ReferenceWeight TubeJacobian IntegralCauchy.
From OpenAI2026aer Require Import FailedBalls InwardBall CurvaturePower.
From Federer Require Import RadonSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PointwiseCurvature.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (var : allard_local_varifold V).
Variable r : R.
Local Notation t := (fun x : X => s (P x)).
Local Notation arg := (fun z : L => t (pos z)).
Hypothesis rp : 0 < r.
Variables (Xi : E -> Hom E (Hom E E)) (D : E -> Hom E E).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation h := (aer_mean_field Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation H := (fun z : L => N (h (base z))).
Local Notation der := (fun z : L => normd (base z)).

Variable chart : X -> R_n R m.
Local Notation N0 := (inner_norm (@euclidean_inner_productP R m)).
Local Notation coords := (fun z : L => chart (base z)).
Local Notation disk := [set z | arg z < r^+2].
Variables (a0 b0 c C : R) (j : nat).

Local Notation failed := (aer_failed_balls V tube chart a0 b0 c).
Hypotheses (coordinate : forall x, U x -> t x = (N0 (chart (P x)))^+2)
  (a0p : 0 < a0) (bp : 0 < b0) (cp : 0 < c)
  (c0 : 0 <= C) (order : (m+4 <= j)%N).
Variable d : R.
Hypothesis bound : forall x, U x -> measure_support mu x -> t x < r^+2 ->
  N (x-P x) <= d*r.

(** Source for [aer_witness_displacement]: blueprint ce:weights,
    eq:ce:payingheight. The positive mass on the inward ball
    supplies a support point with the prescribed displacement. *)
Theorem aer_witness_displacement (x : X) (ell g : R) :
  U x -> t x < r^+2 -> 0 < ell -> 4*(a0*ell) <= r/2 ->
  failed x ell g -> b0*g <= d*r.
Proof.
move=> ux tx ep small balls.
have yr : N0 (chart (P x)) <= r.
  have id : s (P x) = (N0 (chart (P x)))^+2 := coordinate ux.
  have le : s (P x) < r^+2 := tx.
  rewrite id in le; apply: ltW; rewrite ltNge; apply/negP=> rev.
  by move: le; rewrite ltNge (lerXn2r 2 (ltW rp) (inner_norm_nonnegative _ _) rev).
have [w [near pay]] := aer_paying_ball rp a0p ep small yr (erefl true : (2 <= 2)%N).
have [A [mass good]] := balls w near.
have nonempty : exists z, A z /\ measure_support V z.
  apply: contrapT=> empty.
  have sub : A `<=` ~` (measure_support V).
    by move=> z az sz; apply: empty; exists z.
  have nil := measure_null_subset var.1 sub (radon_support_complement_null var.1 var.2).
  by move: mass; rewrite nil lee_fin leNgt mulr_gt0 ?exprn_gt0.
have [z [az sz]] := nonempty.
have [nw high _] := good z az.
have [inside _ _] := pay _ nw.
have [uz support] := @aer_bundle_support R n m U V var z sz.
apply: (le_trans high (@bound (pos z) uz support _)).
have id : s (P (pos z)) = (N0 (coords z))^+2 := coordinate uz.
by rewrite id (ltrXn2r 2 (inner_norm_nonnegative _ _) inside).
Qed.

(** Source for [aer_pointwise_curvature]: blueprint ce:weights,
    eq:ce:pointwisecurvature. Use a witness only where the sum of
    the two norms is positive. *)
Theorem aer_pointwise_curvature (x : X) :
  0 <= d -> U x -> t x < r^+2 ->
  (0 < N (h (P x))+normd (P x) ->
    exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
      N (h (P x))+normd (P x) <= C*ell^+(2*j-4) &
      failed x ell (ell^+j) ]) ->
  N (h (P x))+normd (P x) <= C/b0*(d*r).
Proof.
move=> d0 ux tx witness.
case: (ltP 0 (N (h (P x))+normd (P x)))=> [pos|zero]; last first.
  exact (le_trans zero (mulr_ge0 (divr_ge0 c0 (ltW bp)) (mulr_ge0 d0 (ltW rp)))).
have [ell [es small size data]] := witness pos.
have low := aer_witness_displacement ux tx (andP es).1 small data.
have red := (aer_curvature_power order es (inner_norm_nonnegative _ _) (normr_ge0 _)
  c0 size).1.
apply: (le_trans red (le_trans _ (ler_wpM2l (divr_ge0 c0 (ltW bp)) low))).
by rewrite [in leRHS]mulrA divfK ?(gt_eqF bp).
Qed.

End PointwiseCurvature.
