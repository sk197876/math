(** OpenAI (2026), Lemmas 2.9 and 2.10. Localisation on the base.
    See blueprint lt:new-chart-tail and eq:lt:chart-tail. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialScalarProduct InnerMetric InnerNorm InnerCauchy
  InnerNormInequalities GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws TraceDefinition TraceCyclic HomInnerCoordinates
  HomInnerTrace OrthonormalFamilies FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology HomNormBound RealMetricBackground.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import GaussianKernel GaussianDifferentiation GaussianField GaussianTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianCutoff.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).
Variables (x : X) (s : R).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation u := (@aer_gaussian_direction R m x s).
Local Notation Y := (@aer_gaussian_field R m x s).

(** Source for [aer_chart_cutoff]: blueprint lt:new-chart-tail.
    The continuous majorant eta of the derivative vanishes
    on the working ball. *)
Record aer_chart_cutoff (K : set X) (h : R) (f eta : X -> R)
    (df : V -> Hom V R^o) : Prop := {
  aer_cutoff_regular : is_norm_class_one_field N abs setT f df;
  aer_cutoff_envelope : continuous (eta : X -> line);
  aer_cutoff_values : forall y, 0 <= f y <= 1;
  aer_cutoff_positive : forall y, 0 <= eta y;
  aer_cutoff_differential : forall y v, `|df y v| <= eta y*N v;
  aer_cutoff_inside : forall y, mdist x y < h -> f y = 1 /\ eta y = 0;
  aer_cutoff_outside : forall y, ~ K y -> f y = 0 /\ eta y = 0
}.

(** Source for [aer_local_gaussian]: blueprint lt:new-chart-tail.
    The cut-off is independent of the scale s. *)
Definition aer_local_gaussian (f : X -> R) (y : X) := f y * G y.

(** Source for [aer_local_rate]: blueprint eq:lt:gaussian-curved.
    Logarithmic derivative of the localised kernel. *)
Definition aer_local_rate (f : X -> R) (y : X) :=
  f y * @aer_gaussian_rate R X x m s y.

(** Source for [aer_gaussian_weight]: blueprint eq:lt:gaussian-curved.
    We use the same polynomial factor with f and with eta. *)
Definition aer_gaussian_weight (f : X -> R) (y : X) :=
  aer_local_gaussian f y * (1 + N (u y)^+2).

(** Source for [aer_cutoff_field]: blueprint lt:gaussian. *)
Definition aer_cutoff_field (f : X -> R) (y : X) := f y *: Y y.

Hypothesis sp : 0 < s.

(** Source for [aer_gaussian_weight_nonnegative]: blueprint
    eq:lt:gaussian-curved. *)
Lemma aer_gaussian_weight_nonnegative (f : X -> R) y :
  0 <= f y -> 0 <= aer_gaussian_weight f y.
Proof.
move=> fy.
exact (mulr_ge0 (mulr_ge0 fy (ltW (aer_gaussian_positive x m sp y)))
  (addr_ge0 ler01 (sqr_ge0 _))).
Qed.

Variables (K : set X) (h : R) (f eta : X -> R) (df : V -> Hom V R^o).
Hypothesis cut : aer_chart_cutoff K h f eta df.
Local Notation W := aer_gaussian_weight.
Local Notation Z := (aer_cutoff_field f).

(** Source for [aer_cutoff_field_class]: blueprint lt:gaussian.
    The first variation only requires one derivative. *)
Lemma aer_cutoff_field_class : norm_class GN GN setT Z 1%N.
Proof.
have cf := (@norm_class_firstP R V R^o N abs GN GA setT f).2
  (ex_intro _ df (aer_cutoff_regular cut)).
exact (norm_class_scalar_product cf ((aer_gaussian_field_derivative x s).1 1%N)).
Qed.
Hypothesis s1 : s <= 1.

(** Source for [aer_cutoff_field_size]: blueprint lt:gaussian.
    The same bound holds on the transition region. *)
Lemma aer_cutoff_field_size y : N (Z y) <= W f y.
Proof.
have pos := (andP (aer_cutoff_values cut y)).1.
rewrite /aer_cutoff_field inner_normZ (ger0_norm pos)
  /aer_gaussian_weight /aer_local_gaussian -[leRHS]mulrA.
exact (ler_wpM2l pos (aer_gaussian_field_bound x sp y s1)).
Qed.

Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_m _)
  (@coordinate_basis R m) basis).

(** Source for [aer_cutoff_differential_split]: blueprint lt:gaussian.
    Keep the terms with and without the derivative of the cut-off
    separate. Only the former use eta. *)
Theorem aer_cutoff_differential_split (y : X) (L : Hom V V) :
  has_norm_differential N N setT Z y L ->
  exists D : Hom V V,
    [ /\ forall v, D v = aer_local_gaussian f y *: (v - B (u y) v *: u y),
      tr D = -aer_local_rate f y,
      ON D <= W f y &
      forall v, N (L v - D v) <= W eta y * N v ].
Proof.
move=> dl.
have [cg [dg [fg rule]]] := aer_gaussian_field_derivative x s.
have dy := norm_class_one_differential fg (a:=y) I.
have prod := norm_differential_scalar_product GN GN
  (norm_class_one_differential (aer_cutoff_regular cut) I) dy.
have pos := (andP (aer_cutoff_values cut y)).1.
exists (f y *: dg y); split.
- by move=> v; rewrite (linZ (hom_eval_linear _)) rule scalerA.
- by rewrite linearZ (aer_gaussian_divergence sp dy); change
    (f y * -(@aer_gaussian_rate R X x m s y) = -aer_local_rate f y); rewrite mulrN.
- apply: (@hom_operator_norm_least R V V B B hB hB m _ basis _ _
    (@aer_gaussian_weight_nonnegative f y pos))=> v.
  rewrite (linZ (hom_eval_linear _)) inner_normZ (ger0_norm pos).
  have le := le_trans (hom_operator_norm_bound hB hB basis (dg y) v)
    (ler_wpM2r (inner_norm_nonnegative hB v) (aer_gaussian_derivative_bound sp dy)).
  rewrite /aer_gaussian_weight /aer_local_gaussian -[(f y * G y) * _]mulrA -[leRHS]mulrA.
  exact (ler_wpM2l pos le).
move=> v; rewrite (norm_differential_unique GN GN dl prod) (linZ (hom_eval_linear _)).
change (is_true (N (df y v *: Y y + f y *: dg y v - f y *: dg y v) <= W eta y * N v)).
rewrite addrK inner_normZ.
apply: (le_trans (ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _)
  (aer_cutoff_differential cut y v) (aer_gaussian_field_bound x sp y s1))).
rewrite /aer_gaussian_weight /aer_local_gaussian.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End GaussianCutoff.
