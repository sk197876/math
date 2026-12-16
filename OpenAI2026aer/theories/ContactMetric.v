(** OpenAI (2026), proof of Proposition 4.3.
    Uniform bounds for the metric on the working chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormMetricScaleContinuity RealMetricBackground
  ContinuousMultilinearOne NormHigherDifferentialFirst NormOperatorNormUP
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  NormRegularityOperations ContinuousOperatorUP ScalarNormalizationRegularity
  NormRegularityLocal FiniteNormMetricCompactness HomSpaceNormTopology InnerNormInequalities.
From Federer Require Import CriticalLocalDerivativeBound InnerConvex.
From Allard Require Import AllardOrthogonalProjectors.
From OpenAI2026aer Require Import ChartJacobian DilationMetric InwardHigher
  ContactSlope ContactInterior ContactOperator.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ContactMetric.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R m n)).
Local Notation space := (real_norm_metric_space GO).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation U := [set L : H | injective L].
Local Notation K := [set L : space | forall v : E,
  N v/2 <= NV (L v) /\ NV (L v) <= 2*N v].

Local Notation X := (inner_metric_space hA).
Local Notation cls := (@aer_inward_derivatives R E V N NV GN GV).
Local Notation e := (@coordinate_basis R m).

(** Source for [aer_contact_metric_point]: blueprint
    eq:st:centre. At each point of the working patch
    the differential belongs to the compact family. *)
Lemma aer_contact_metric_point (A : set X) (psi : E -> V) (k : R)
    (x : X) (L : H) :
    aer_contact_interior_metric A psi k -> A x -> k*N x <= 1/6 ->
    has_norm_differential N NV A psi x L -> K L.
Proof.
move=> metric ax small dl v.
have [P [dp h]] := metric _ ax.
rewrite (norm_differential_unique GN GV dp dl) in h.
have le := le_trans (h v) (ler_wpM2r (inner_norm_nonnegative hA v) small).
rewrite ler_norml in le; move/andP: le=> [lo hi].
have nn := inner_norm_nonnegative hA v.
by split; lra.
Qed.

(** Source for [aer_contact_metric_slope]: blueprint
    eq:st:chart-bound. Pass from the variation bound
    to the norm of the actual differential field. *)
Lemma aer_contact_metric_slope (A : set X) (psi : E -> V)
    (M : E -> H) (j : nat) (k : R) :
    (2 <= j)%N -> 0 <= k -> is_inner_convex A ->
    norm_class GN GV A psi j -> cls A psi j k ->
    (forall z, A z -> has_norm_differential N NV A psi z (M z)) ->
    forall x D, has_norm_differential N ON A M x D ->
    forall v, ON (D v) <= k*N v.
Proof.
move=> jp kn convex reg high dm x D dD.
apply: (@critical_local_lipschitz_differential_bound R E H N ON GN GO
  A A M x D k dD (norm_differential_interior dD)).
move=> u v au av; apply: (norm_operator_least (op (M u-M v))
  (mulr_ge0 kn (inner_norm_nonnegative hA _)))=> w.
rewrite (linB (hom_eval_linear _)).
exact (@aer_contact_slope R E V N NV GN GV A psi j k M jp kn convex
  reg high dm u v au av w).
Qed.

(** Source for [aer_contact_metric_volume]: blueprint
    eq:st:scaled-volume and eq:st:chart-bound. Apply
    the chain rule at a point of injectivity. *)
Lemma aer_contact_metric_volume (A : set X) (M : E -> H) (x : X)
    (C k r : R) :
    A x -> K (M x) -> 0 <= C -> 0 <= r -> k*r <= 1 ->
    norm_class GN GO A M 1%N ->
    (forall D, has_norm_differential N ON A M x D -> forall v, ON (D v) <= k*N v) ->
    (forall D, has_norm_differential ON abs U J (M x) D -> forall L, `|D L| <= C*ON L) ->
    forall D, has_norm_differential N abs A (fun y => J (M y)) x D ->
      forall v, r * `|D v| <= C*N v.
Proof.
move=> ax kl cn rn small cm slope cost D dD v.
have [P p] := (@norm_class_firstP R E H N ON GN GO A M).1 cm.
have [Q q] := (@norm_class_firstP R H R^o ON abs GO GA U J).1
  (@aer_jacobian_factor_class R m n 1%N).
have inj := (@aer_contact_operator_compact R m n).2 _ kl.
have dp := norm_class_one_differential p ax.
have dq := norm_class_one_differential q inj.
have chain := norm_differential_chain GN GO GA dp dq.
have restricted := norm_differential_restrict (fun y (h : A y /\ U (M y)) => h.1)
  (norm_differential_interior chain) dD.
rewrite (norm_differential_unique GN GA restricted chain) hom_compE.
have le := le_trans (cost _ dq (P x v)) (ler_wpM2l cn (slope _ dp v)).
apply: (le_trans (ler_wpM2l rn le)).
rewrite mulrCA; apply: (ler_wpM2l cn).
rewrite mulrA [r*k]mulrC; exact (ler_piMl (inner_norm_nonnegative hA _) small).
Qed.

(** Source for [aer_contact_base_metric]: blueprint
    eq:st:scaled-volume, eq:st:chart-bound and lt:scalar.
    A single dimensional constant applies to the whole
    family of inherited charts and all working scales. *)
Theorem aer_contact_base_metric :
    exists C, 2 <= C /\
    forall (A Q : set X) (psi : E -> V) (M : E -> H) (j : nat) (k r : R),
    (2 <= j)%N -> 0 <= k -> 0 <= r -> k*r <= 1 ->
    is_inner_convex A -> Q `<=` A -> (forall z, Q z -> k*N z <= 1/6) ->
    norm_class GN GV A psi j -> cls A psi j k ->
    aer_contact_interior_metric A psi k ->
    norm_class GN GO A M 1%N ->
    (forall z, A z -> has_norm_differential N NV A psi z (M z)) ->
    aer_base_metric_bounds A M Q r C C.
Proof.
have [C [big cap]] := @aer_contact_operator_constants R m n.
have cn := le_trans (ler0n R 2) big.
exists C; split=> // A Q psi M j k r jp kn rn small convex qa narrow
  reg high metric cm dm.
have point x (qx : Q x) := aer_contact_metric_point metric (qa _ qx)
  (narrow _ qx) (dm _ (qa _ qx)).
have slope := @aer_contact_metric_slope A psi M j k jp kn convex reg high dm.
have unit i : N (e i) = 1.
  by apply: inner_norm_value; [exact: ler01|rewrite (@coordinate_basis_orthonormal R m) eqxx /= expr1n].
constructor=> x qx.
- exact (cap _ (point _ qx)).1.
- move=> v; have le := (point _ qx v).1.
  by apply: (le_trans _ (ler_wpM2r (inner_norm_nonnegative hB _) big)); lra.
- move=> i; have le := (point _ qx (e i)).2.
  by rewrite unit mulr1 in le; exact (le_trans le big).
- move=> D dD v i.
  have le := norm_operator_bound (op (D v)) (e i).
  rewrite unit mulr1 in le.
  apply: (le_trans (ler_wpM2l rn (le_trans le (slope _ _ dD v)))).
  rewrite mulrA [r*k]mulrC; apply: (ler_wpM2r (inner_norm_nonnegative hA _)).
  exact (le_trans small (le_trans (ler1n R 2) big)).
exact (@aer_contact_metric_volume A M x C k r (qa _ qx) (point _ qx)
  cn rn small cm (slope x) (cap _ (point _ qx)).2).
Qed.
End ContactMetric.
