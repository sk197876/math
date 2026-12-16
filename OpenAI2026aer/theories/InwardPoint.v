(** OpenAI (2026), Lemma 8.1. The bounds needed in the first variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor InwardRank ChartLocal
  VariationContinuity InwardCollarDepth RadialKernel RadialWeights.
From Federer Require Import HomOperatorNorm HomNormBound InnerCauchy.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPoint.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation H1 := (Hom V V).
Local Notation ON0 := (@euclidean_operator_norm R n n).
Local Notation GA0 := (@euclidean_operator_norm_is_norm R n n).
Local Notation laws := (continuous_operator_norm_laws (@euclidean_hom_operator_space R n n)).
Variables (S : set Y) (s rho : V -> R) (u : V -> V).
Variables (p : nat) (r h : R) (f : R -> R) (a : V -> R).
Variables (Z : V -> V) (D : V -> H1).
Local Notation G := (@aer_horizontal_test R n m S D).
Local Notation div := (@aer_base_divergence R m n S D).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation thin y := (aer_inward_thin p r h f (s y)).
Local Notation bulk y := (aer_inward_bulk p r h f (s y)).
Local Notation weight y := (aer_phi p r (s y)).


(** Source for [aer_inward_bound]: blueprint eq:in:radialfield.
    A common constant for the field, its projected derivative,
    and the divergence error. *)
Definition aer_inward_bound (c L : R) := 1+(c*c+c)*L.

(** Source for [aer_inward_bound_size]: blueprint eq:in:radialfield. *)
Lemma aer_inward_bound_size (c L : R) :
  0 <= c -> 0 <= L ->
  1 <= aer_inward_bound c L /\ c*L <= aer_inward_bound c L.
Proof.
move=> cn ln.
have pos := mulr_ge0 (mulr_ge0 cn cn) ln.
have prod := mulr_ge0 cn ln.
rewrite /aer_inward_bound mulrDl; split; lra.
Qed.

(** Source for [aer_inward_at]: blueprint eq:in:radialfield and
    eq:in:thinmass. The error in the divergence is measured
    relative to the bulk weight. *)
Record aer_inward_at (L : R) (y : V) : Prop := {
  (** Source for [aer_inward_at_value]: blueprint eq:in:radialfield. *)
  aer_inward_at_value : NV (Z y) <= L*h^+2*r*weight y;
  (** Source for [aer_inward_at_derivative]: blueprint eq:in:thinmass. *)
  aer_inward_at_derivative : ON0 (G y) <= L*weight y;
  (** Source for [aer_inward_at_radial]: blueprint eq:in:radialfield. *)
  aer_inward_at_radial : exists (b0 : R) (D1 : H1),
    [ /\ `|b0| <= L*thin y, (forall v, D1 v = (b0*B (u y) v) *: u y) &
      ON0 (G y-D1) <= L*h^+2*weight y ];
  (** Source for [aer_inward_at_divergence]: blueprint eq:in:thinmass. *)
  aer_inward_at_divergence :
    `|div y-a y*thin y| <= L*h^+p.+1*bulk y;
  (** Source for [aer_inward_at_edge]: blueprint eq:in:thinmass. *)
  aer_inward_at_edge : div y <> a y*thin y -> h*r < r-rho y < 2*h*r
}.

(** Source for [aer_inward_at_off]: blueprint eq:in:radialfield.
    Only derivatives tangent to the reference manifold occur. *)
Lemma aer_inward_at_off (L : R) (y : V) :
  (0 < p)%N -> 0 < r -> r^+2 <= s y ->
  Z y = 0 -> (forall v, D y (tau y v) = 0) -> div y = 0 ->
  aer_inward_at L y.
Proof.
move=> pp rp high nil zero eqn.
have wt := aer_phi_outside pp rp high.
have th : thin y = 0 by rewrite /aer_inward_thin wt mulr0.
have bu : bulk y = 0 by rewrite /aer_inward_bulk th wt subrr.
have op : G y = 0.
  apply: hom_ext=> v.
  by rewrite /aer_horizontal_test !hom_compE zero (lin0 (hom_linear _)) (lin0 (hom_eval_linear _)).
constructor.
- by rewrite nil wt mulr0 inner_norm0.
- by rewrite op wt mulr0 (real_seminorm_zero GA0.1).
- exists 0,0; split.
  + by rewrite th mulr0 normr0.
  + by move=> v; rewrite (lin0 (hom_eval_linear _)) mul0r scale0r.
  by rewrite op subrr wt mulr0 (real_seminorm_zero GA0.1).
- by rewrite eqn th bu !mulr0 subrr normr0.
by move=> ne; exfalso; apply: ne; rewrite eqn th mulr0.
Qed.

(** Source for [aer_inward_at_combine]: blueprint eq:in:thinmass.
    Restore the leading radial term when estimating the full
    derivative and keep it separate for the stress estimate. *)
Lemma aer_inward_at_combine (y : V) (c L b : R) (D1 : H1) :
  0 <= c -> 0 <= L -> 0 < r -> 0 < h -> h^+2 <= 1 ->
  0 <= thin y <= weight y -> 0 <= bulk y -> NV (u y) <= 1 ->
  `|b| <= thin y -> (forall v, D1 v = (b*B (u y) v)*:u y) ->
  NV (Z y) <= c*(L*h^+2*weight y)*r ->
  ON0 (G y-D1) <= (c*c+c)*(L*h^+2*weight y) ->
  `|div y-a y*thin y| <= c*L*h^+p.+1*bulk y ->
  (div y <> a y*thin y -> h*r < r-rho y < 2*h*r) ->
  aer_inward_at (aer_inward_bound c L) y.
Proof.
move=> cn ln rp hp small /andP[tn tw] bn un coeff radial value rest err edge.
have wn := le_trans tn tw.
have [one large] := aer_inward_bound_size cn ln.
have rn := mulr_ge0 (addr_ge0 (mulr_ge0 cn cn) cn) ln.
have rank := le_trans (aer_inward_rank_norm un radial) (le_trans coeff tw).
have rem : ON0 (G y-D1) <= (c*c+c)*L*h^+2*weight y.
  by rewrite !mulrA in rest *.
constructor=> //.
- have eq : c*(L*h^+2*weight y)*r = c*L*h^+2*r*weight y by ring.
  rewrite eq in value.
  exact (le_trans value (ler_wpM2r wn (ler_wpM2r (ltW rp) (ler_wpM2r (sqr_ge0 h) large)))).
- exact (aer_inward_horizontal_norm rn small wn rank rem).
- exists b,D1; split=> //.
  + have lead := ler_wpM2r tn one.
    rewrite mul1r in lead; exact (le_trans coeff lead).
  have le : (c*c+c)*L <= aer_inward_bound c L by rewrite /aer_inward_bound; lra.
  exact (le_trans rem (ler_wpM2r wn (ler_wpM2r (sqr_ge0 h) le))).
exact (le_trans err (ler_wpM2r bn (ler_wpM2r (ltW (exprn_gt0 p.+1 hp)) large))).
Qed.

(** Source for [aer_inward_divide]: blueprint eq:in:thinmass.
    Division by the volume density contributes just a bounded
    factor to the cutoff error. *)
Lemma aer_inward_divide (X0 j b c L : R) (y : V) :
  0 < j -> `|j^-1| <= c ->
  `|X0-j*b*thin y| <= L*h^+p.+1*bulk y ->
  `|X0/j-b*thin y| <= c*L*h^+p.+1*bulk y.
Proof.
move=> jp bound err.
have same : X0/j-b*thin y = j^-1*(X0-j*b*thin y).
  have eqn : j^-1*(X0-j*b*thin y) = X0/j-(j^-1*j)*(b*thin y) by ring.
  by rewrite eqn (mulVf (lt0r_neq0 jp)) mul1r.
rewrite same normrM.
by apply: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) bound err)); rewrite !mulrA.
Qed.
End InwardPoint.
