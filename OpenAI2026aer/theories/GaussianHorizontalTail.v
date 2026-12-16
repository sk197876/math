(** OpenAI (2026), Lemma 2.10. The transition term in the
    horizontal part of the Gaussian height test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section GaussianHorizontalTail.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (Q : G) (E : J) (F : Hom V T).
Hypothesis frame : aer_horizontal_frame Q E F.
Local Notation lift := (aer_horizontal_transport E F).
Variables (x : Y) (s : R) (K : set Y) (h : R) (f eta : Y -> R)
  (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (s1 : s <= 1) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation rate := (aer_local_rate x s f).
Local Notation u := (aer_gaussian_direction x s).
Local Notation field := (aer_cutoff_field x s f).
Local Notation W := (aer_gaussian_weight x s f).
Local Notation tail := (aer_gaussian_weight x s eta).
Variable S : G.
Local Notation L := (aer_tilt_operator Q S).
Local Notation tilt := (aer_tilt Q S).
Local Notation sv D := (tr D - IP L (lift D)).

(** Source for [aer_horizontal_trace_difference]: blueprint
    eq:lt:height-gaussian. The difference is estimated on the
    parameter space before contraction with the two projections. *)
Lemma aer_horizontal_trace_difference (A D : Hom T T) :
  `|sv A - sv D| <= (m%:R + tilt) * OT (A-D).
Proof.
have eqn : lift (A-D) = lift A - lift D.
  by apply: hom_ext=> v; rewrite /aer_horizontal_transport (linB (hom_eval_linear _))
    !hom_compE (linB (hom_eval_linear _)) (linB (hom_linear E)).
have le : `|IP L (lift (A-D))| <= OT (A-D)*tilt.
  rewrite (aer_pairing_trace _ (aer_tilt_symmetric Q S))
    (trace_cyclic _ _ L).
  apply: (le_trans (aer_tilt_trace_test Q S _)).
  exact (ler_wpM2r (andP (aer_tilt_trace_square Q S).1).1
    (aer_horizontal_transport_norm frame _)).
have same : sv A - sv D = tr (A-D) - IP L (lift (A-D)).
  have algebra (r t v w : R) : r-t-(v-w) = r-v-(t-w) by ring.
  rewrite eqn [tr (A-D)]linearB (bilBr (inner_bilinear (hom_inner_productP hB hB basis))).
  exact (algebra _ _ _ _).
rewrite same mulrDl [tilt*_]mulrC.
exact (le_trans (ler_normB _ _) (lerD (aer_ambient_trace_bound _) le)).
Qed.

(** Source for [aer_gaussian_horizontal_tail]: blueprint eq:lt:height-gaussian
    and eq:lt:chart-tail. Remove only the derivative of the cut-off. *)
Lemma aer_gaussian_horizontal_tail (y : Y) (A : Hom T T) :
  has_norm_differential NT NT setT field y A ->
  `|sv A - (-rate y - gg y * (tilt-aer_radial_defect S (E (u y))))| <=
    (m%:R+tilt)*tail y.
Proof.
move=> da.
destruct (aer_cutoff_differential_split sp cut s1 da) as [D [form trace op rest]].
have bn := @aer_gaussian_weight_nonnegative R m x s sp eta y (aer_cutoff_positive cut y).
have high : OT (A-D) <= tail y.
  apply: (@hom_operator_norm_least R T T (@euclidean_inner_product R m)
    (@euclidean_inner_product R m) hA hA m _ (@coordinate_basisP R m) _ _ bn)=> v.
  by rewrite (linB (hom_eval_linear _)); exact (rest v).
have le := aer_horizontal_trace_difference A D.
rewrite trace (aer_horizontal_gaussian_pairing frame S form) in le.
exact (le_trans le (ler_wpM2l (addr_ge0 (ler0n R m)
  (andP (aer_tilt_trace_square Q S).1).1) high)).
Qed.
End GaussianHorizontalTail.
