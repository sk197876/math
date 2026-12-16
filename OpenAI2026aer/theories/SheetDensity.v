(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    The local representation on each compact part of the domain. *)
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
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section SheetDensity.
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

(** Source for [aer_sheet_cut]: blueprint lt:jacobian, proof of
    item:lt:jac:count. Restrict the given Allard representation to a
    compact set without changing its coefficients. *)
Lemma aer_sheet_cut (C : set X) :
  compact C -> C `<=` U ->
  (forall i, @is_locally_rectifiable_set R n m (A i `&` C)) /\
  varifold_weight (cut C) =
    @rectifiable_sum_measure R n m k (fun i => A i `&` C).
Proof.
move=> cc cu.
have [chi [Dchi [O [K [M [[oo [co plateau]] [ck [ku off]] _ _ _]]]]]] :=
  @allard_radial_smooth_localisation R n U C op cc cu.
have ok : O `<=` K.
  move=> x ox; apply: contrapT=> out.
  by have := (off x out).1; rewrite (plateau x ox)=> /eqP; rewrite oner_eq0.
have ck' : C `<=` interior K.
  by move=> x cx; exact: (filterS ok (open_nbhs_nbhs (conj oo (co x cx)))).
have mc := borel_regular_borel_measurable (@hausdorff_measure_is_measure R X m)
  (@hausdorff_measure_borel_regular R X m)
  (closed_borel_set (compact_closed (@metric_hausdorff R X) cc)).
have [rect meas series] := @allard_local_base_cut_integral_series R n m U V C K c A
  ck ku ck' mc (aer_sheets_inside sheets) (aer_sheets_measurable sheets)
  (aer_sheets_rectifiable sheets) (aer_sheets_series sheets).
have local i : @is_locally_rectifiable_set R n m (A i `&` C).
  split; first exact (meas i).
  by move=> J _; apply: measure_rectifiable_subset (rect i)=> x [].
split; first exact local.
exact: (rectifiable_varifold_weight local (fun i => set_varifold_set_varifold (local i)) series).
Qed.
(** Source for [aer_sheet_density]: blueprint lt:jacobian, proof
    of item:lt:jac:count, eq:lt:jac:representation. The identity
    holds for Hausdorff almost every point of the open set,
    including the points outside all the sheets. *)
Theorem aer_sheet_density :
  measure_almost_everywhere_on H U [set x |
    partial_function_graph (density mu) x (th x)].
Proof.
have mh := @hausdorff_measure_is_measure R X m.
have [K [O [keys pieces _ cover]]] := @open_set_compact_exhaustion R n U op.
pose bad := [set x | ~ partial_function_graph (density mu) x (th x)].
have null j : H (O j `&` bad) = 0.
  have [ck ku] := keys j.
  have [oo ok] := pieces j.
  have [loc weight] := aer_sheet_cut ck ku.
  have c0 i : (0 < k i)%R by rewrite ltr0n; exact: (aer_coefficients_positive sheets i).
  have [_ rad] := allard_3_1 (allard_local_base_cut_varifold var ck ku).
  rewrite weight in rad.
  have ae := @rectifiable_sum_density_ae R n m k (fun i => A i `&` K j)
    c0 loc (fun C cc => radon_compact_finite rad cc).
  apply: (measure_null_subset mh _ ae)=> x [ox fail]; split=> // value.
  apply: fail.
  have agree B (bo : B `<=` O j) : varifold_weight (cut (K j)) B = mu B.
    exact: (@local_varifold_weight_base_cut R n m U V (K j) B (subset_trans bo ok)).
  apply: (allard_density_local_agreement m oo ox agree _).1.
  rewrite weight.
  have same : th x = @rectifiable_sum_density R n k (fun i => A i `&` K j) x.
    apply: nonnegative_sum_ext=> i _; have kx := ok _ ox.
    by rewrite /= /setI /=; case: asboolP=> ax; case: asboolP=> //; tauto.
  by rewrite same.
have big := measure_null_countable_union mh (countableP [set: nat]) (fun j _ => null j).
apply: (measure_null_subset mh _ big)=> x [ux fail].
by have [j _ ox] := cover x ux; exists j.
Qed.
(** Source for [aer_sheet_tangent]: blueprint lt:jacobian, proof
    of item:lt:jac:count, before eq:lt:jac:area. We use Allard
    (1972), 3.5(1)(b), p. 432, on a compact restriction. *)
Lemma aer_sheet_tangent (C O : set X) i :
  compact C -> C `<=` U -> open O -> O `<=` C ->
  measure_almost_everywhere_on H (A i `&` O)
    (partial_function_agreement (tangent mu)
      (tangent (measure_restrict H (A i `&` C)))).
Proof.
move=> cc cu oo oc.
have [loc weight] := aer_sheet_cut cc cu.
have c0 j : (0 < k j)%R by rewrite ltr0n; exact: (aer_coefficients_positive sheets j).
have [meas rad] := allard_3_1 (allard_local_base_cut_varifold var cc cu).
rewrite weight in meas rad.
have ae := @rectifiable_sum_tangent_agree R n m k (fun j => A j `&` C)
  c0 loc meas rad i.
rewrite -weight in ae.
apply: (measure_null_subset (@hausdorff_measure_is_measure R X m) _ ae).
move=> x [[ax ox] fail]; split; first exact (conj ax (oc x ox)).
move=> [T [t1 t2]]; apply: fail; exists T; split=> //.
have same : measure_restrict (varifold_weight (cut C)) O = measure_restrict mu O.
  apply: funext=> B; rewrite /measure_restrict.
  apply: local_varifold_weight_base_cut=> y [oy _]; exact: oc.
have onorm : @open (real_norm_metric_space GN) O.
  exact: ((continuousP (fun y : real_norm_metric_space GN => (y : X))).1
    (@euclidean_distribution_norm_to_inner R n) _ oo).
apply/approximate_tangent_planeE.
rewrite -(@approximate_tangent_cone_open_restrict R E N GN mu m O x onorm ox)
  -same (@approximate_tangent_cone_open_restrict R E N GN _ m O x onorm ox).
exact: (approximate_tangent_planeE _ _ _).1 t1.
Qed.
(** Source for [aer_sheet_domination]: blueprint lt:jacobian,
    eq:lt:jac:null. A coefficient of a sheet is at least one. *)
Lemma aer_sheet_domination (C B : set X) i :
  compact C -> C `<=` U -> B `<=` C -> H (A i `&` B) <= mu B.
Proof.
move=> cc cu bc.
have [_ weight] := aer_sheet_cut cc cu.
rewrite -(@local_varifold_weight_base_cut R n m U V C B bc) weight.
have c1 : 1 <= (k i)%:E by rewrite lee_fin ler1n; exact (aer_coefficients_positive sheets i).
apply: (le_trans _ (@nonnegative_sum_term R nat setT
  (fun j => (k j)%:E * H ((A j `&` C) `&` B)) i I)).
rewrite -setIA (setIidr bc).
have h := lee_wpmul2r (measure_nonnegative (@hausdorff_measure_is_measure R X m)
  (A i `&` B)) c1.
by rewrite mul1e in h.
Qed.

(** Source for [aer_sheet_integer]: blueprint lt:jacobian, proof
    of item:lt:jac:count. Use Allard (1972), 3.5(1)(c), p. 432. *)
Lemma aer_sheet_integer (C : set X) i :
  compact C -> C `<=` U ->
  measure_almost_everywhere_on H (A i `&` C) [set x |
    exists q : nat, (0 < q)%N /\ partial_function_graph (density mu) x (q%:R)%:E].
Proof.
move=> cc cu.
have iv : is_local_integral_varifold V.
  split=> //; exists c,A; split.
  - exact: (aer_coefficients_positive sheets).
  - exact: (aer_sheets_inside sheets).
  - exact: (aer_sheets_measurable sheets).
  - exact: (aer_sheets_rectifiable sheets).
  exact: (aer_sheets_series sheets).
pose good := [set x | exists q : nat, (0 < q)%N /\
  partial_function_graph (density mu) x (q%:R)%:E].
have null : mu (~` good) = 0 := allard_local_3_5_1_c op iv.
rewrite /measure_almost_everywhere_on -/good setDE -setIA.
have cmp := aer_sheet_domination i cc cu (@subIsetl X C (~` good)).
have bound := measure_mono (local_varifold_weight_is_measure var) (@subIsetr X C (~` good)).
apply/le_anti/andP; split; last exact: (measure_nonnegative (@hausdorff_measure_is_measure R X m) _).
by apply: (le_trans cmp); rewrite -null.
Qed.
End SheetDensity.
