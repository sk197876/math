(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 387:
    the original H^m wedge xi current on U
    is specified by its actual test integrals.
    Existence is separate and uses the preceding
    density-current construction without an ambient Radon hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentEvaluation MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section RectifiableSourceUP.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable xi:X->exterior_power X m.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).

(** Source for [is_current_rectifiable_source]: the original
    density-current notation H^m wedge xi in
    4.1.30, p. 387, expanded on every
    original compact target test. No representation
    or flatness premise is built into this specification. *)
Definition is_current_rectifiable_source (T:C):Prop:=
  forall phi,is_measure_integral H (real_total_integrand
    (fun x=>pairing (xi x) (@current_test_value R h2 n U hU m phi x)))
    (@current_value R h2 n U hU m T phi)%:E.

(** Source for [current_rectifiable_source_unique]: the original
    integral action determines the density current,
    4.1.7, p. 356, used in 4.1.30, p. 387. *)
Theorem current_rectifiable_source_unique (T S:C):
  is_current_rectifiable_source T->is_current_rectifiable_source S->T=S.
Proof.
move=>hT hS;apply:(@current_values_extensional R h2 n m U hU)=>phi.
exact:(EFin_inj (measure_integral_unique (hT phi) (hS phi))).
Qed.
End RectifiableSourceUP.
