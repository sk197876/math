(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    Divergence of the weighted coordinate field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartDivergence.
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
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cc : norm_class GV GI W C 1%N) (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Variable g : V -> V.
Hypotheses (cg : norm_class GV GV setT g 1%N)
  (tang : forall y, S y -> norm_tangent_cone NV S y (g y)).
Local Notation u := (@aer_chart_field R m n psi C g).
Local Notation w := (fun x => J (M x) *: u x).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

(** Source for [aer_chart_divergence]: blueprint lt:new-divergence,
    eq:lt:div:euclid. The coordinate field u and the Jacobian J
    are differentiated on the parameter domain. *)
Theorem aer_chart_divergence (x : E) (F : Hom V V) (D : Hom E E)
    (T : projection_grassmann R n m) :
  A x -> has_norm_differential NV NV setT g (psi x) F ->
  has_norm_differential N N A w x D ->
  (forall v, norm_tangent_cone NV S (psi x) v -> (set_val T : Hom V V) v = v) ->
  tr D = IP F (set_val T) * J (M x).
Proof.
move=> ax df dw fixed.
have laws := @aer_chart_tangent R m n S W A phi psi chart C M dc dm.
have into z (az : A z) := (norm_coordinate_backward_membership chart az).2.
have cp := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have cf := @norm_class_compose_on R E V V N NV NV GN GV GV A setT psi g 1
  (fun _ _ => I) cp cg.
have cu := @norm_class_compose_on R E V (Hom V E) N NV OI GN GV GI A W psi C 1 into cp cc.
have cx := @aer_class_apply R V E NV N GV GN OI GI (op n m) E N GN A _ _ _ cu cf.
have [Du smooth] := (@norm_class_firstP R E E N N GN GN A u).1 cx.
have du := norm_class_one_differential smooth ax.
have [P field] := (@norm_class_firstP R E H N ON GN GO A M).1 cm.
have dp := norm_class_one_differential field ax.
have [L jac] := (@norm_class_firstP R H R^o ON abs GO GA [set Z : H | injective Z] J).1
  (@aer_jacobian_factor_class R m n 1).
have inj z (az : A z) : injective (M z).
  have [inv _ _] := @laws z az; exact: (can_inj inv).
have dj := norm_class_one_differential jac (inj x ax).
have dvol := @norm_differential_compose_on R E H R^o N ON abs GN GO GA A _ M J x _ _
  inj dp dj.
have [D' [dw' trace]] := @simon_7_1_weighted_coordinate_differential R m A
  (fun z => J (M z)) u x _ _ dvol du.
rewrite (norm_differential_unique GN GN dw dw') trace hom_compE.
have rep z (az : A z) : g (psi z) = M z (u z).
  have [_ fixv _] := @laws z az.
  exact: esym (fixv _ (@tang _ (norm_coordinate_backward_membership chart az).1)).
have sym := @aer_second_symmetric R E V N NV GN GV ON (op m n) A psi M x _ dm dp.
have eqn := @simon_7_1_tangent_field_chart_differential R m n A setT psi M g u x
  (P x) F (Du x) (fun _ _ => I) rep (@dm x ax) dp df du (fun v t => sym t v).
have [inv _ image] := @laws x ax.
have proj v : (set_val T : Hom V V) (M x v) = M x v.
  by apply: fixed; rewrite image; exists v.
exact (@aer_chart_weighted_trace R m n T (M x) (C (psi x)) proj inv (Du x) F
  (P x (u x)) _ dj eqn).
Qed.
End ChartDivergence.
