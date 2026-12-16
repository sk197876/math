(** OpenAI (2026), Propositions 7.4 and 8.4.
    A pointwise curvature bound in terms of the second moment. *)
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
From Federer Require Import MeasureRestriction.
From OpenAI2026aer Require Import MassLevels.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanCurvatureMoment.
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
Local Notation cost := (b0^+2*c/2).
Variable B : R.
Hypothesis second : is_measure_integral (measure_restrict V disk)
  (real_total_integrand (fun z => (len z)^+2)) B%:E.

(** Source for [aer_witness_second_moment]: blueprint ce:weights,
    eq:ce:payingheight. Use the same inward ball without a radial
    weight. Its contribution includes the factor ell to the power m. *)
Lemma aer_witness_second_moment (x : X) (ell g : R) :
  U x -> t x < r^+2 -> 0 < ell -> 4*(a0*ell) <= r/2 ->
  0 < g -> failed x ell g -> cost*g^+2*ell^+m <= B.
Proof.
move=> ux tx ep small gp balls.
have yr : N0 (chart (P x)) <= r.
  have id : s (P x) = (N0 (chart (P x)))^+2 := coordinate ux.
  have le : s (P x) < r^+2 := tx.
  rewrite id in le; apply: ltW; rewrite ltNge; apply/negP=> rev.
  by move: le; rewrite ltNge (lerXn2r 2 (ltW rp) (inner_norm_nonnegative _ _) rev).
have [w [near pay]] := aer_paying_ball rp a0p ep small yr (erefl true : (2 <= 2)%N).
have [A [mass good]] := balls w near.
have inc : A `<=` disk.
  move=> z az.
  have [near0 _ _] := good z az.
  have [inside _ _] := pay _ near0.
  have id : s (P (pos z)) = (N0 (coords z))^+2 := coordinate (set_valP z).
  by rewrite /= id (ltrXn2r 2 (inner_norm_nonnegative _ _) inside).
have mass0 : ((c*ell^+m)%:E <= measure_restrict V disk A)%E.
  by rewrite /measure_restrict (setIidr inc).
have p := exprn_gt0 2 (mulr_gt0 bp gp).
have lo z (az : A z) : (b0*g)^+2/2 < (len z)^+2.
  have [_ ge _] := good z az.
  apply: (lt_le_trans _ (lerXn2r 2 (ltW (mulr_gt0 bp gp)) (inner_norm_nonnegative _ _) ge)).
  by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
have cost0 := divr_gt0 p (ltr0n R 2).
apply: (le_trans _ (aer_mass_lower_level (measure_restrict_is_measure var.1 disk)
  cost0 second (fun z => sqr_ge0 _) lo mass0)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_mean_curvature_moment]: blueprint ce:weights,
    eq:ce:curvature, and in:finish, eq:in:selectedenergy. The choice
    of order in Proposition 7.3 absorbs the volume of the inward ball
    in the pointwise estimate. *)
Theorem aer_mean_curvature_moment (x : X) :
  U x -> t x < r^+2 ->
  (0 < N (h (P x))+normd (P x) ->
    exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
      N (h (P x))+normd (P x) <= C*ell^+(2*j-4) &
      failed x ell (ell^+j) ]) ->
  (N (h (P x)))^+2 <= C^+2/cost*B.
Proof.
move=> ux tx witness.
have pc : 0 < cost by rewrite divr_gt0 ?mulr_gt0 ?exprn_gt0.
have den := divr_ge0 (sqr_ge0 C) (ltW pc).
have hp := inner_norm_nonnegative hB (h (P x)).
have dp0 : 0 <= normd (P x) := normr_ge0 _.
case: (ltP 0 (N (h (P x))+normd (P x)))=> [pos|nil]; last first.
  have b0' : 0 <= B.
    have mr := measure_restrict_is_measure var.1 disk.
    apply: (aer_real_integral_nonnegative mr second).
    apply: (measure_almost_everywhere_mono mr _ (measure_almost_everywhere_true mr)).
    by move=> z _; exact (sqr_ge0 _).
  have zero : N (h (P x)) = 0 by apply/eqP; rewrite eq_le hp andbT; exact (le_trans (ler_wpDr dp0 (lexx _)) nil).
  by rewrite zero expr0n /= mulr_ge0.
have [ell [es small size data]] := witness pos.
have low := aer_witness_second_moment ux tx (andP es).1 small (exprn_gt0 j (andP es).1) data.
have red := (aer_curvature_power order es hp dp0 c0 size).2.
apply: (le_trans (ler_wpDr (sqr_ge0 (normd (P x))) (lexx _)) (le_trans red _)).
apply: (le_trans _ (ler_wpM2l den low)).
by rewrite [in leRHS]mulrA [in leRHS]mulrA divfK ?(gt_eqF pc).
Qed.

End MeanCurvatureMoment.
