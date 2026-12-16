(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Agreement of the two ways of counting a fibre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionPrecomposition
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureIntegralUP ExtendedRealOrderTopology MeasureRestriction
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground
  MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum NonnegativeSumSupport
  MeasureApproximateTangentUP MeasureApproximateJacobian EuclideanLinearJacobian
  MetricDensities RectifiableSetUP MeasureRectifiableSubset EuclideanDistributionMeasureContext
  AdmissibleDeformationRectifiableLocal ClassOneDomainNullImage.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity
  AllardRectifiableTangent AllardIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalIntegralCut AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalVarifoldOpenRestriction AllardRadialSmoothLocalisation AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage DensityCount.
From Federer Require Import NonnegativeSumRestriction.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section CountAgreement.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Local Notation density := (@metric_density R X m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation k := (fun i => ((c i)%:R : R)).
Local Notation th := (@rectifiable_sum_density R n (fun i => (c i)%:R) A).
Hypotheses (op : open U) (var : allard_local_varifold V) (sheets : aer_sheets V A c).
Variables (p : X -> X) (D : X -> Hom E E).
Hypothesis smooth : is_norm_class_one_field N N U p D.
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x)
  (set_val (T : G) : Hom E E))).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation d := (@upper_metric_density R X m mu).
Local Notation count := (@aer_density_count R n m U V p D).
Local Notation series := (@aer_fibre_count R X X p A c).
Local Notation mh := (@hausdorff_measure_is_measure R X m).

(** Source for [aer_sheet_exceptional_image]: blueprint lt:jacobian,
    proof of item:lt:jac:count. Discard the images of two null sets
    and the image of the part with zero Jacobian. *)
Lemma aer_sheet_exceptional_image (i : nat) :
  H (p @` (A i `\` W)) = 0.
Proof.
have [K [O [keys pieces _ cover]]] := @open_set_compact_exhaustion R n U op.
have null j : H (p @` ((A i `&` O j) `\` W)) = 0.
  have [ck ku] := keys j.
  have [oo ok] := pieces j.
  have mc := borel_regular_borel_measurable mh (@hausdorff_measure_borel_regular R X m)
    (closed_borel_set (compact_closed (@metric_hausdorff R X) ck)).
  have rect := @aer_sheets_rectifiable _ _ _ _ _ _ _ sheets i (K j) ck ku.
  have meas := measure_measurable_intersection mh (aer_sheets_measurable sheets i) mc.
  have tangent_agree := aer_sheet_tangent op var sheets i ck ku oo ok.
  have integer := aer_sheet_integer op var sheets i ck ku.
  have crit := aer_sheet_zero_jacobian smooth ck ku (@subIsetr X (A i) (K j)) rect meas.
  have transport (B good : set X) (err : H ((A i `&` B) `\` good) = 0) :=
    @class_one_domain_hausdorff_null_image R n n m U ((A i `&` B) `\` good) p
      (ex_intro _ D smooth) (fun x hx => @aer_sheets_inside _ _ _ _ _ _ _ sheets i x hx.1.1) err.
  have bad_t := transport _ _ tangent_agree.
  have bad_i := transport _ _ integer.
  apply: (measure_null_subset mh _ (measure_null_union mh bad_t (measure_null_union mh bad_i crit))).
  move=> y [x [[ax ox] out] <-].
  apply: contrapT=> failure.
  have kx := ok x ox.
  have [T [t1 t2]] : partial_function_agreement (tangent mu)
      (tangent (measure_restrict H (A i `&` K j))) x.
    by apply: contrapT=> bad; apply: failure; left; exists x.
  have [q [q0 val]] : exists q : nat,
      (0 < q)%N /\ partial_function_graph (density mu) x (q%:R)%:E.
    by apply: contrapT=> bad; apply: failure; right; left; exists x.
  have nz : J x T != 0%R.
    apply/eqP=> zero; apply: failure; right; right.
    exists x=> //; split; first by split.
    by exists T.
  apply: out; split; first exact (ku _ kx).
  exists q,T; split=> //.
  by rewrite lt_neqAle eq_sym nz euclidean_linear_jacobian_nonnegative.
have total := measure_null_countable_union mh (countableP [set: nat]) (fun j _ => null j).
apply: (measure_null_subset mh _ total)=> y [x [ax out] <-].
have [j _ ox] := cover x (@aer_sheets_inside _ _ _ _ _ _ _ sheets i x ax).
by exists j=> //; exists x.
Qed.
(** Source for [aer_count_agreement]: blueprint lt:jacobian, proof
    of item:lt:jac:count, summation after eq:lt:jac:area. A single
    exceptional set in the target suffices for all fibres. *)
Theorem aer_count_agreement :
  measure_almost_everywhere H [set y | count y = series y].
Proof.
have ae := aer_sheet_density op var sheets.
pose bad := U `\` [set x | partial_function_graph (density mu) x (th x)].
have first := @class_one_domain_hausdorff_null_image R n n m U bad p
  (ex_intro _ D smooth) (fun x hx => hx.1) ae.
have others := measure_null_countable_union mh (countableP [set: nat])
  (fun i _ => aer_sheet_exceptional_image i).
apply: (measure_null_subset mh _ (measure_null_union mh first others)).
move=> y fail; apply: contrapT=> out; apply: fail.
change (count y = series y).
rewrite /aer_density_count -nonnegative_sum_restrict aer_fibre_count_points.
apply: nonnegative_sum_ext=> x xy.
case: (boolP (x \in W))=> [/set_mem wx|outside].
- have equal : partial_function_graph (density mu) x (th x).
    by apply: contrapT=> err; apply: out; left; exists x=> //; split; first exact wx.1.
  move: equal; rewrite metric_density_graph=> equal.
  rewrite equal.1 /rectifiable_sum_density.
  apply: nonnegative_sum_ext=> i _.
  by case: (pselect (A i x))=> ax; [rewrite (asboolT ax) (mem_set ax)|
    rewrite (asboolF ax); case: (boolP (x \in A i))=> // /set_mem].
rewrite nonnegative_sum_zero // => i _.
case: (boolP (x \in A i))=> // /set_mem ax.
exfalso; apply: out; right; exists i=> //; exists x=> //.
by split=> // wx; move: outside; rewrite (mem_set wx).
Qed.
End CountAgreement.
