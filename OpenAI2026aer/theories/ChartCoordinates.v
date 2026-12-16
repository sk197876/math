(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    The coordinate field and the chart volume. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartCoordinates.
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

(** Source for [aer_chart_derivatives]: blueprint lt:new-divergence,
    eq:lt:div:xi. Both chart differentials are of class one. *)
Lemma aer_chart_derivatives :
  exists (C : V -> Hom V E) (M : E -> H),
    [ /\ norm_class GV GI W C 1%N, norm_class GN GO A M 1%N,
      forall y, W y -> has_norm_differential NV N W phi y (C y) &
      forall x, A x -> has_norm_differential N NV A psi x (M x) ].
Proof.
have [C [cc dc]] := @aer_derivative_field R V E NV N GV GN OI GI (op n m)
  W phi 1 (norm_coordinate_class_forward chart).
have [M [cm dm]] := @aer_derivative_field R E V N NV GN GV ON GO (op m n)
  A psi 1 (norm_coordinate_class_backward chart).
by exists C,M.
Qed.

Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cc : norm_class GV GI W C 1%N) (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).

(** Source for [aer_chart_tangent]: blueprint lt:new-divergence,
    eq:lt:div:xi, by Federer (1969), 3.1.22, p. 236. *)
Lemma aer_chart_tangent x :
  A x -> [ /\ cancel (M x) (C (psi x)),
    forall v, norm_tangent_cone NV S (psi x) v -> M x (C (psi x) v) = v &
    norm_tangent_cone NV S (psi x) = range (M x) ].
Proof.
move=> ax.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have d : has_norm_differential N NV A psi (phi (psi x)) (M x).
  by rewrite (norm_coordinate_cancel chart ax); exact: dm.
have [inv [fixv image]] := norm_coordinate_tangent_inverse chart sy wy (@dc _ wy) d.
by split.
Qed.

Variable g : V -> V.
Hypothesis cg : norm_class GV GV setT g 1%N.

(** Source for [aer_chart_field]: blueprint lt:new-divergence,
    eq:lt:div:xi. Use the differential of the forward chart on
    tangent vectors. *)
Definition aer_chart_field (x : E) := C (psi x) (g (psi x)).

(** Source for [aer_chart_field_class]: blueprint lt:new-divergence,
    eq:lt:div:euclid. *)
Theorem aer_chart_field_class :
  norm_class GN GN A (fun x => J (M x) *: aer_chart_field x) 1%N.
Proof.
have into x (ax : A x) := (norm_coordinate_backward_membership chart ax).2.
have cp := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have cf := @norm_class_compose_on R E V V N NV NV GN GV GV A setT psi g 1
  (fun _ _ => I) cp cg.
have cu := @norm_class_compose_on R E V (Hom V E) N NV OI GN GV GI A W psi C 1 into cp cc.
have cx := @aer_class_apply R V E NV N GV GN OI GI (op n m) E N GN A _ _ _ cu cf.
have inj x (ax : A x) : injective (M x).
  have [inv _ _] := aer_chart_tangent ax; exact: (can_inj inv).
have cj := @norm_class_compose_on R E H R^o N ON abs GN GO GA A _ M J 1
  inj cm (@aer_jacobian_factor_class R m n 1).
exact (@norm_class_scalar_product R E E N N GN GN A _ _ 1 cj cx).
Qed.
End ChartCoordinates.
