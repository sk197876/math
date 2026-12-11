(** Federer (1969), 4.1.30, pp. 387–388:
    the zero field satisfies every original source
    hypothesis, including the empty rectifiable nonzero locus.
    These laws retain arbitrary degrees and empty domains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingPairing PairingLinear
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation SmoothCompactSet
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic MeasureAlmostUP
  MeasureIntegralUP SummableRealFunctionUP MeasurableFunctionUP MeasurableTotalBasic
  LatticeL1ApproximationLaws HausdorffMeasure RectifiableSetUP
  CountablyMeasureRectifiableOperations CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP CurrentRectifiableSourceArithmetic CurrentRectifiableSourceSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_zero_locus]: the literal
    W={xi<>0} in 4.1.30, p. 387,
    is empty for the actual zero field. *)
Lemma current_rectifiable_zero_locus (R:realType) n m:
  @current_rectifiable_field_locus R n m (fun _=>0)=set0.
Proof. apply/seteqP;split=>x;by rewrite /current_rectifiable_field_locus eqxx. Qed.

(** Source for [current_rectifiable_zero_field]: the original
    summable-field and rectifiability hypotheses of 4.1.30,
    p. 387, permit the zero field. No
    finite ambient Hausdorff measure is needed. *)
Theorem current_rectifiable_zero_field (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U):
  @is_current_rectifiable_field R h2 n m U K (fun _=>0).
Proof.
pose X:=R_n R n.
pose XT:=inner_metric_space (@euclidean_inner_productP R n).
pose H:=@hausdorff_measure R XT m.
pose hH:=@hausdorff_measure_is_measure R XT m.
constructor.
- exact:(@measurable_total_constant R X
    [the topologicalType of real_norm_metric_space
      (@current_vector_mass_real_norm R h2 n m)] H hH 0%R).
- exists 0%R.
  rewrite (real_seminorm_zero (@current_vector_mass_real_norm R h2 n m).1).
  exact:real_total_zero_integral hH.
- by move=>x _.
- rewrite current_rectifiable_zero_locus;split.
  + exact:(@countably_measure_rectifiable_null R XT H m set0 hH (measure_empty hH)).
  + by rewrite (measure_empty hH);exact:ltry.
- rewrite /measure_almost_everywhere_on current_rectifiable_zero_locus set0D.
  exact:measure_empty hH.
Qed.

(** Source for [current_rectifiable_zero_source]: the exact
    density-current action in 4.1.30, p. 387,
    sends the zero field to the zero current. *)
Theorem current_rectifiable_zero_source (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x):
  @is_current_rectifiable_source R h2 n m U hU (fun _=>0) 0.
Proof.
exact:(@current_rectifiable_source_zero_action R h2 n m U hU).
Qed.

(** Source for [current_rectifiable_zero_source_value]: the
    opaque source current agrees with the literal zero
    current, using its independent action law, 4.1.30,
    p. 387, rather than its existence witness. *)
Theorem current_rectifiable_zero_source_value (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (hXi:@is_current_rectifiable_field R h2 n m U K (fun _=>0)):
  @CurrentRectifiableSource.value R h2 n m U hU K (fun _=>0) hXi=0.
Proof.
exact:(current_rectifiable_source_unique
  (@CurrentRectifiableSource.laws R h2 n m U hU K (fun _=>0) hXi)
  (@current_rectifiable_zero_source R h2 n m U hU)).
Qed.
