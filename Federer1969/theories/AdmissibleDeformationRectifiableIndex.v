(** Federer (1969), 4.2.2, p. 398, supporting "If T is rectifiable, so
    are f_{#u}T and H_u(f,g)T".  First, the restriction of a rectifiable
    current of any dimension to an open set is rectifiable (positive
    dimension by 4.1.28(5), p. 385; dimension zero by the point
    representation of 4.1.24, p. 381).  Second, a rectifiable current
    belongs to R_{m,K}(U) for every compact K whose interior contains its
    support (4.1.28(2), p. 384, in positive dimension; 4.1.29, p. 386, in
    dimension zero). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction MeasureUP
  SmoothCompactSet IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  ZeroRectifiableCompactIndex AdmissibleDeformationRectifiableRestriction
  AdmissibleDeformationRectifiableZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationRectifiableIndex.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).

(** Source for [rectifiable_current_open_restriction]: the restriction
    of a rectifiable current T in R_m(U) to an open set O is
    rectifiable, for every dimension m; used without comment for "If T
    is rectifiable, so are f_{#u}T and H_u(f,g)T", Federer 4.2.2,
    p. 398. *)
Theorem rectifiable_current_open_restriction m
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T)
    (O : set X) (hO : @open XT O)
    (hA : measure_measurable (@NormalisedCurrent.measure R h2 n m U hU T hT)
      [set z : UT | O (set_val z)]) :
  @is_rectifiable_current R h2 n U hU m T ->
  @is_rectifiable_current R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT
      [set z : UT | O (set_val z)] hA).
Proof.
case: m T hT hA=> [|j] T hT hA.
  exact: rectifiable_current_zero_open_restriction.
exact: rectifiable_current_positive_open_restriction.
Qed.

(** Source for [rectifiable_current_interior_index]: a rectifiable
    current belongs to R_{m,K}(U) for every compact K whose interior
    contains its support, by 4.1.28(2), p. 384, and, in dimension zero,
    4.1.29, p. 386; supporting Federer 4.2.2, p. 398. *)
Theorem rectifiable_current_interior_index m (K : smooth_compact_set hNX U)
    (T : @current_space R h2 n U hU m) :
  @is_rectifiable_current R h2 n U hU m T ->
  (forall x, @current_support R h2 n U hU m T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  @is_rectifiable_current_supported_in R h2 n m U hU K T.
Proof.
case: m T=> [|j] T hT hInterior.
  apply: (@rectifiable_zero_compact_index_iff R h2 n U hU K T).2.
  split=> // x hx.
  exact: (norm_domain_interior_member hNX (hInterior x hx)).
have hCompact := rectifiable_current_compact_support hT.
have h2' := ((@federer_4_1_28 R h2 n j.+1 U hU T hCompact (ltn0Sn j)).1).1
  hT.
exact: h2' K hInterior.
Qed.
End AdmissibleDeformationRectifiableIndex.
