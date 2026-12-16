(** MK2, Corollary 3.17. Reconstruct the derivative of
    the finite-dimensional velocity field from the actual
    scalar derivatives of its coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialFiniteSynthesis
  NormDifferentialScalar NormDifferentialLocal NormOpenDomainLaws NormHigherCurveDerivativeUP
  EuclideanCoordinateTopology FiniteCoordinates RealCurvePolynomialDerivatives
  NormedCurveDerivativeUP RealCurveDerivativeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachVectorVelocity.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation NV := (inner_norm hV).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation NS := (fun z : R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).

Lemma mk2_coordinate_derivatives_to_vector (f : R -> V) t (v:V) :
  (forall i, has_real_curve_derivative (fun z=>f z i) t (v i)) ->
  has_normed_curve_derivative NV f t v.
Proof.
move=> hc.
have hD i := real_curve_derivative_full_differential (hc i).
have [L [hL hValue]] := @norm_differential_finite_synthesis R R^o V NS NV GS GV
  setT t [the finType of 'I_m] e (fun i z=> f z i)
  (fun i=>scalar_coefficient_linear_map (v i)) (@norm_full_domain_interior R R^o NS t) hD.
have hEq z : (\sum_i f z i *: e i)=f z := euclidean_coordinate_expansion (f z).
have hF := @norm_differential_domain_agreement R R^o V NS NV GS setT _ f t L
  (fun z _=>hEq z) hL.
have hVelo := (proj1 (@norm_differential_real_source R V NV GV setT f t L) hF).2.
have he : L 1=v.
  rewrite hValue.
  rewrite -[RHS](euclidean_coordinate_expansion v).
  apply: eq_bigr=> i _.
  by change (((1:R)*(v i))*:e i=(v i)*:e i); rewrite mul1r.
by rewrite he in hVelo.
Qed.
End ReachVectorVelocity.

From Federer Require Import RealMetricBackground NormMetric InnerMetric EuclideanDistributionMeasureContext
  EuclideanCoordinateMetric FieldCoordinateFunctional NormedCurveLinearMap
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction.
From MK2 Require Import ReachContinuousVelocity.

Section ReachVectorVelocityRepresentative.
Variables (R : realType) (m : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hV).
Local Notation G := (inner_norm_real_norm hV).
Local Notation VM := (real_norm_metric_space G).
Local Notation VX := (inner_metric_space hV).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu I).
Local Notation hn := (measure_restrict_is_measure hm I).
Local Notation AE F := (measure_almost_everywhere_on mu I F).
Local Notation cproj := (@field_coordinate_functional R m).

Lemma mk2_coordinate_of_vector_derivative (f : U -> V) (w : V) t i :
  has_normed_curve_derivative N f t w ->
  has_real_curve_derivative (fun x=>f x i) t (w i).
Proof.
move=> hD.
have hB : norm_bounded_linear N (fun z:R^o=>`|z|) (cproj i).
  exists 1; split; first exact: ler01.
  by move=> z; rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have h := @normed_curve_derivative_linear_image R V R^o N (fun z=>`|z|) G (cproj i)
  f t w hB hD.
exact: (scalar_normed_curve_derivative _ _ _).1 h.
Qed.

Lemma mk2_lipschitz_path_continuous_velocity (f v : U -> V) (L : R) :
  0<=L -> (forall s t, N (f s-f t)<=L*`|s-t|) ->
  AE [set t | has_normed_curve_derivative N f t (v t)] ->
  continuous (v : U -> VM) ->
  forall t : U, 0<t<1 -> has_normed_curve_derivative N f t (v t).
Proof.
move=> hL hLip hDer hCont t ht.
apply: mk2_coordinate_derivatives_to_vector=> i.
have hLip' s x : `|f s i-f x i| <= L*`|s-x|.
  have h := euclidean_coordinate_norm_bound i (f s-f x).
  by move: h; rewrite !ffunE; move=> h; exact: le_trans h (hLip s x).
have hDer' : AE [set t | has_real_curve_derivative (fun x=>f x i) t (v t i)].
  by apply: (measure_almost_everywhere_mono hn _ hDer)=> x hx; exact: mk2_coordinate_of_vector_derivative.
have hC : continuous (fun x:U=>(v x i:U)).
  move=> x.
  exact: continuous_comp (continuous_comp (hCont x) (@euclidean_distribution_norm_to_inner R m (v x)))
    (@euclidean_coordinate_continuous R m i (v x:VX)).
apply: (@mk2_lipschitz_curve_derivative_continuous_representative R (fun x=>f x i)
  (fun x=>v x i) L t hL hLip' hDer' ht)=> eps he.
have hN := hC t _ (@nbhsx_ballx R U (v t i) eps he).
have [r hr hB] := (proj1 (metricType_numDomainType.nbhs_mdistP t _)) hN.
exists r; split=> // x _ hx.
have hdist : mdist t x < r by rewrite real_line_metric_distanceE distrC.
have h := hB x hdist.
change (is_true (`|v t i-v x i|<eps)) in h.
by rewrite distrC.
Qed.
End ReachVectorVelocityRepresentative.
