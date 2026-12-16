(** OpenAI (2026), proof of Proposition 4.3.
    Bounds for the Jacobian on a compact set of linear maps. *)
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
  NormRegularityLocal FiniteNormMetricCompactness HomSpaceNormTopology
  InnerNormInequalities InnerNormDifferential.
From OpenAI2026aer Require Import ChartJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactDerivative.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation c := (6/5:R).
Variables (A K : set X) (f : X -> Y).


(** Source for [aer_contact_compact_derivative]: blueprint
    eq:st:chart-bound. Bound the continuous field of one-linear
    maps on a compact subset of its domain. *)
Theorem aer_contact_compact_derivative :
    @compact (real_norm_metric_space gx) K -> K `<=` A ->
    norm_class gx gy A f 1%N ->
    exists C, 0 < C /\ forall x, K x -> forall D,
      has_norm_differential NX NY A f x D -> forall v, NY (D v) <= C*NX v.
Proof.
move=> ck ka [_ [F [df cf]]].
have gn := continuous_multilinear_norm_is_norm gy (law 1%N).
have [C [cp bound]] := @norm_class_zero_compact_bounded R X (Z 1%N)
  NX (ZN 1%N) gx gn A K F ck ka cf.
exists C; split=> // x kx D dd v.
have same := (@norm_higher_differential_first R X Y NX NY gx gy
  Z ev ZN law A f x (F x)).1 (df _ (ka _ kx)).
rewrite (norm_differential_unique gx gy dd same).
apply: (le_trans (norm_operator_bound (continuous_multilinear_one_norm_laws
  (law 1%N) (F x)) v)).
exact (ler_wpM2r (real_seminorm_nonnegative gx.1 _) (bound _ kx)).
Qed.
End CompactDerivative.

Section ContactOperator.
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
Local Notation A := [set L : H | injective L].
Local Notation K := [set L : space | forall v : E,
  N v/2 <= NV (L v) /\ NV (L v) <= 2*N v].

(** Source for [aer_contact_operator_compact]: blueprint
    eq:st:centre and eq:st:chart-bound. The closed bounds
    on each direction define a compact family of maps.
    Every member is injective. *)
Lemma aer_contact_operator_compact : compact K /\ K `<=` A.
Proof.
have cont (v : E) : continuous (fun L : space => (NV (L v) : line)).
  apply: (@metric_fixed_lipschitz_continuous R space line _ (N v)
    (inner_norm_nonnegative hA _))=> L M.
  change (is_true (`|NV (L v)-NV (M v)| <= N v * ON (L-M))).
  have bd := norm_operator_bound (op (L-M)) v.
  rewrite (linB (hom_eval_linear _)) mulrC in bd.
  exact (le_trans (inner_norm_reverse_triangle hB _ _) bd).
have closed0 : closed K.
  have eqn : K = \bigcap_(v in setT)
      ([set L : space | N v/2 <= NV (L v)] `&` [set L : space | NV (L v) <= 2*N v]).
    by apply/seteqP; split=> L le v; [move=> _; exact (le v)|exact (le v I)].
  rewrite eqn; apply: closed_bigI=> v _; apply: closedI.
  - exact ((@continuous_closedP space line _).1 (cont v) _ (@closed_ge R _)).
  exact ((@continuous_closedP space line _).1 (cont v) _ (@closed_le R _)).
split.
- have [d [base hd]] := hom_space_finite_basis (@coordinate_basisP R m)
    (@coordinate_basisP R n).
  apply: (subclosed_compact closed0 (@finite_norm_metric_ball_compact R H ON GO
    d base hd 2))=> L kl.
  exact (norm_operator_least (op L) (ler0n R 2) (fun v => (kl v).2)).
move=> L kl x y same.
have lower := (kl (x-y)).1.
rewrite (linB (hom_linear _)) same subrr inner_norm0 in lower.
apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hA) eq_le (inner_norm_nonnegative hA).
by apply/andP; split=> //; lra.
Qed.

(** Source for [aer_contact_operator_constants]: blueprint
    eq:st:scaled-volume and eq:st:chart-bound. Both the
    volume density and its reciprocal are bounded on K.
    The same constant bounds its first differential. *)
Theorem aer_contact_operator_constants :
    exists C, 2 <= C /\ forall L, K L ->
      C^-1 <= J L <= C /\
      forall D, has_norm_differential ON abs A J L D ->
        forall W, `|D W| <= C*ON W.
Proof.
have [ck ka] := aer_contact_operator_compact.
have reg := @aer_jacobian_factor_class R m n 1%N.
have nz L (al : A L) : J L != 0.
  exact (lt0r_neq0 ((euclidean_linear_jacobian_top_positive L).2 al)).
have ci := @norm_class_compose_on R H R^o R^o ON abs abs GO GA GA A _ J
  (fun t => t^-1) 1 nz reg (scalar_reciprocal_norm_class R 1).
have [a [ap high]] := @norm_class_zero_compact_bounded R H R^o ON abs GO GA
  A K J ck ka (norm_class_continuous reg).
have [b [bp low]] := @norm_class_zero_compact_bounded R H R^o ON abs GO GA
  A K (fun L => (J L)^-1) ck ka (norm_class_continuous ci).
have [c [cp derivative]] := aer_contact_compact_derivative ck ka reg.
pose C := 2+a+b+c.
have big : 2 <= C by rewrite /C; lra.
exists C; split=> // L kl.
have jp := (euclidean_linear_jacobian_top_positive L).2 (ka _ kl).
have ip : 0 < (J L)^-1 by rewrite invr_gt0.
have pos : 0 < C := lt_le_trans (ltr0n R 2) big.
split.
- apply/andP; split.
  + have bd := low _ kl; rewrite (gtr0_norm ip) in bd.
    by rewrite -[J L]invrK (lef_pV2 pos ip); rewrite /C; lra.
  have bd := high _ kl; rewrite (gtr0_norm jp) in bd.
  by rewrite /C; lra.
move=> D diff W; apply: (le_trans (derivative _ kl D diff W)).
by apply: (ler_wpM2r (real_seminorm_nonnegative GO.1 _)); rewrite /C; lra.
Qed.
End ContactOperator.
