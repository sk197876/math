(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Comparison of the two integrals using the separated mass at each failure. *)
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
From OpenAI2026aer Require Import FailedBalls NormalFrequency TubeCurvatureMoment
  CurvaturePower CurvatureCharge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeCurvature.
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
Variables (S K W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (p : nat) (r a : R).
Local Notation t := (fun x : X => s (P x)).
Local Notation arg := (fun z : L => t (pos z)).
Hypotheses (rp : 0 < r) (p3 : (3 <= p)%N)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Variables (Xi : E -> Hom E (Hom E E)) (D : E -> Hom E E).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation h := (aer_mean_field Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation H := (fun z : L => N (h (base z))).
Local Notation der := (fun z : L => normd (base z)).
Local Notation f z := (a*aer_phi p r (arg z)).
Local Notation wt := (@aer_tube_weight R n m S U Xi D true).
Local Notation int g v := (is_measure_integral V (real_total_integrand g) v%:E).
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S h D).
Variable chart : X -> R_n R m.
Local Notation N0 := (inner_norm (@euclidean_inner_productP R m)).
Local Notation coords := (fun z : L => chart (base z)).
Local Notation disk := [set z | arg z < r^+2].
Variables (a0 b0 c C M : R) (j : nat).
Local Notation cost := ((1/4)^+p*b0^+2*c/2).
Local Notation failed := (aer_failed_balls V tube chart a0 b0 c).
Hypotheses (coordinate : forall x, U x -> t x = (N0 (chart (P x)))^+2)
  (ap : 0 < a) (a0p : 0 < a0) (bp : 0 < b0) (cp : 0 < c)
  (c0 : 0 <= C) (order : (m+4 <= j)%N).

(** Source for [aer_tube_weighted_curvature]: blueprint ce:weights,
    eq:ce:curvature. Choose the output order of Proposition 7.3
    at least m. Compare at each point with the height integral on
    one inward ball and integrate the resulting bound. *)
Theorem aer_tube_weighted_curvature :
  (V disk <= M%:E)%E ->
  (forall x, U x -> t x < r^+2 -> 0 < N (h (P x))+normd (P x) ->
    exists ell, [ /\ 0 < ell <= 1, 4*(a0*ell) <= r/2,
      N (h (P x))+normd (P x) <= C*ell^+(2*j-4) &
      failed x ell (ell^+j) ]) ->
  aer_weighted_curvature V S s p r a (C^+2/cost*M) h normd.
Proof.
move=> mass data.
have [J [B [ji bi]]] := aer_tube_curvature_integrals tube dist dp var proper ck ks
  a rp p3 outside high tensor dh.
exists J, B; split=> //.
have p2 := leq_trans (erefl true : (2 <= 3)%N) p3.
have co z : arg z = (N0 (coords z))^+2 := coordinate (set_valP z).
apply: (@aer_curvature_integral_bound R L V var.1 m p a r arg len coords b0 c
  rp ap bp cp p2 co C H der J B M ji bi mass).
move=> l tl.
have hp z : 0 <= H z := inner_norm_nonnegative hB _.
have dp0 z : 0 <= der z := normr_ge0 _.
case: (ltP 0 (H l+der l))=> [positive|zero].
- have [ell [ep small curv balls]] := data (pos l) (set_valP l) tl positive.
  apply: (@aer_curvature_at_witness R L V var.1 m p a r arg len coords
    a0 b0 c rp ap a0p bp cp p2 co j C H der order c0 hp dp0 l J ell ji tl ep small curv).
  move=> w near; have [A [measure good]] := balls w near.
  exists A; split=> // z az.
  by have [nw low _] := good z az.
have j0 : 0 <= J.
  apply: (aer_real_integral_nonnegative var.1 ji).
  apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> x _.
  have tx : 0 <= arg x by rewrite /arg /= (coordinate (set_valP x)) sqr_ge0.
  exact (mulr_ge0 (mulr_ge0 (ltW ap) (andP (aer_phi_bounds p r tx)).1) (sqr_ge0 _)).
have q0 : 0 < (1/4:R) by rewrite divr_gt0.
have pc : 0 < cost.
  have val := mulr_gt0 (mulr_gt0 (exprn_gt0 p q0) (exprn_gt0 2 bp)) cp.
  by rewrite divr_gt0.
have lh := hp l; have ld := dp0 l.
have both : H l = 0 /\ der l = 0 by split; lra.
rewrite both.1 both.2 !expr0n /= addr0 mulr0.
exact (mulr_ge0 (divr_ge0 (sqr_ge0 C) (ltW pc)) j0).
Qed.

End TubeCurvature.
