(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Existence of the two weighted integrals on the tube. *)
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
  SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RadialWeights TangentTensor TensorDerivative
  RelativeDerivative MeanField ReferenceWeight TubeJacobian IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeCurvatureMoment.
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

(** Source for [aer_tube_curvature_integrals]: blueprint ce:weights,
    eq:ce:curvature. Subtract the displacement term from the
    integral of the reference weight. *)
Lemma aer_tube_curvature_integrals :
  exists J G0, int (fun z => f z*(len z)^+2) J /\
    int (fun z => f z*((H z)^+2+(der z)^+2)) G0.
Proof.
have [J ji] := aer_tube_moment tube dist dp var proper ck ks rp outside a p3
  (aer_tube_height_continuous dp).
have [B bi] := aer_tube_moment tube dist dp var proper ck ks rp outside a p3
  (@aer_tube_weight_continuous R n m S U k tube Xi D true high tensor dh).
exists J, (B-J); split=> //.
have diff := real_total_integral_subtract var.1 bi ji.
have eqn : (fun z => f z*wt z - f z*(len z)^+2) =
    (fun z => f z*((H z)^+2+(der z)^+2)).
  apply: funext=> z; rewrite /aer_tube_weight /aer_reference_weight /=.
  by ring.
by rewrite -eqn.
Qed.

End TubeCurvatureMoment.
