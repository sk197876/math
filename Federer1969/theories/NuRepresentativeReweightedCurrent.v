(** Federer (1969), 4.2.26, p. 430. Replace integer
    multiplicities in the rectifiable representation of 4.1.28. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient GrassmannAbbreviations
  EuclideanInnerProduct RealNormUP NormMetric InnerNorm InnerMetric
  NormDifferentialUP
  HilbertFormCompactness EuclideanLinearMaps
  ExteriorGrading ExteriorNorm AssociatedSubspace SimpleElementary
  RectifiableSetUP MeasureRectifiableSubset MeasureApproximateTangentUP
  FiniteMeasurableTangentRestriction HausdorffMeasure MeasureUP
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  CountablyMeasurableUP CountablyMeasurableFunctions SmoothCompactSet
  CurrentSpaces CurrentCoefficientNorms CurrentVectorCompleteness
  CurrentSimpleVectorEuclideanNorm IntegralCurrentClassesUP
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSourceExistence CurrentIntegerSimpleDensityRectifiable
  NuRepresentativeMultiplicity NuRepresentativeMultiplicitySummable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuRepresentativeReweightedCurrent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n d : nat.
Local Notation m := d.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation CT := (@current_space R h2 n U hU m).
Variable K : smooth_compact_set hNX U.
Variable B : set X.
Variable g : X -> V.
Hypothesis hB : measure_measurable H B.
Hypothesis hRect : @is_measure_m_rectifiable R IT H m B.
Hypothesis hBK : B `<=` smooth_compact_carrier K.
Hypothesis hGOff : forall x, ~ B x -> g x = 0.
Hypothesis hGLp : is_measure_lp_function H 1%R
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN))).
Hypothesis hIntegerGeometry : measure_almost_everywhere_on H B [set x |
  exists q : nat, simple (g x) /\ (0 < q)%N /\ EN (g x) = q%:R /\
  measure_approximate_tangent_cone hNX (measure_restrict H B) m x =
    [set z | FedererSimple.T (g x) z]].

Variable a : nat -> int.
Local Notation w := (fun x => @nu_multiplicity_vector R a V VN (g x)).

(** Source for [nu_reweighted_integer_tangent_source]: the
    integer coefficient changes on the original carrier used to
    produce the two rectifiable currents in Federer 4.2.26, p. 430. *)
Lemma nu_reweighted_integer_tangent_source c :
  0 <= c -> (forall q, `|((a q)%:~R : R)| <= c * q%:R) ->
  exists Q : CT,
    @is_rectifiable_current R h2 n U hU m Q /\
    @is_current_rectifiable_source R h2 n m U hU w Q /\
    is_measure_lp_function H 1%R
      (partial_function_total (fun x => (w x : real_norm_metric_space hVN))) /\
    (forall x, ~ B x -> w x = 0).
Proof.
move=> hc ha.
have hH := @hausdorff_measure_is_measure R IT m.
have [hWLP hSum] := @nu_multiplicity_vector_summable R X V VN hVN H hH
  g a c (@current_multivector_mass_separable R h2 n m) hGLp hc ha.
have hWOff x : ~ B x -> w x = 0.
  by move=> hx; rewrite /nu_multiplicity_vector (@hGOff x hx) scaler0.
pose C := @current_rectifiable_field_locus R n m w.
have hCB : C `<=` B.
  move=> x hx; apply: contrapT => hX.
  change (is_true (w x != 0)) in hx.
  by move: hx; rewrite (@hWOff x hX) eqxx.
have hC : measure_measurable H C.
  pose f := partial_function_total
    (fun x => (w x : real_norm_metric_space hVN)).
  have hClosed : @closed (real_norm_metric_space hVN) [set 0].
    apply: accessible_closed_set1; apply: hausdorff_accessible.
    exact: metric_hausdorff.
  have hMeas := @measurable_function_nonzero_locus R X
    (real_norm_metric_space hVN) H hH 0 f hClosed hWLP.2.1.1.
  have e : partial_function_nonzero_locus 0 f = C.
    apply/seteqP; split=> x.
    - move=> [v [hv hn]]; change (w x = v) in hv.
      change (is_true (w x != 0)); apply/eqP => hw.
      exact: hn (eq_trans (esym hv) hw).
    - move=> hx; exists (w x); split; first reflexivity.
      change (is_true (w x != 0)) in hx; exact/eqP.
  by rewrite -e.
have hCRect := @measure_rectifiable_subset R IT H m B C hCB hRect.
have hCone := @finite_measurable_subset_approximate_tangent_equal R m n B C
  hB hC hCB hRect.2.
have hOnB :=
  (measure_almost_everywhere_on_implication H B _).1 hIntegerGeometry.
have hOnC := (measure_almost_everywhere_on_implication H C _).1 hCone.
have hData : measure_almost_everywhere_on H C [set x |
    simple (w x) /\ exists q : nat, EN (w x) = q%:R /\
    measure_approximate_tangent_cone hNX (measure_restrict H C) m x =
      [set z | FedererSimple.T (w x) z]].
  apply/(measure_almost_everywhere_on_implication H C _).
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH hOnB hOnC)) => x [hAt hConeAt] hx.
  have [q [hSimple [hq [hEN hTangent]]]] := hAt (hCB x hx).
  have hNorm : VN (g x) = q%:R.
    by rewrite (@current_simple_vector_euclidean_norm R h2 n m (g x)
      (fun _ => hSimple)).
  pose r := @nu_multiplicity_factor R a (VN (g x)).
  have eW : w x = r *: g x := erefl.
  have hr : r != 0.
    apply/eqP=> hr; change (is_true (w x != 0)) in hx.
    by move: hx; rewrite eW hr scale0r eqxx.
  have hSimpleW : simple (w x).
    rewrite eW; exact: simple_scale (ltn0Sn d) hSimple.
  split; first exact hSimpleW.
  exists `|a q|%N; split.
  - rewrite -(@current_simple_vector_euclidean_norm R h2 n m (w x)
      (fun _ => hSimpleW)).
    by rewrite (@nu_multiplicity_vector_weight R a V VN hVN (g x) q hq hNorm)
      -intr_norm -natr_absz.
  rewrite (hConeAt hx) hTangent; apply/seteqP; split=> z.
  - exact: (associated_scale_nonzero (g x) hr z).2.
  exact: (associated_scale_nonzero (g x) hr z).1.
have hTangentW : measure_almost_everywhere_on H C [set x |
    simple (w x) /\ measure_approximate_tangent_cone hNX
      (measure_restrict H C) m x = [set z | FedererSimple.T (w x) z]].
  apply/(measure_almost_everywhere_on_implication H C _).
  apply: (measure_almost_everywhere_mono hH _
    ((measure_almost_everywhere_on_implication H C _).1 hData)).
  by move=> x hAt hx; have [hSimple [q [_ hConeW]]] := hAt hx.
have hField : @is_current_rectifiable_field R h2 n m U K w.
  constructor; [exact hWLP.2.1.1|exact hSum| |exact hCRect|exact hTangentW].
  move=> x hx; apply: hWOff => hBX; exact: hx (@hBK x hBX).
have [Q hQ] := @current_rectifiable_source_exists R h2 n m U hU K w hField.
have hLattice : measure_almost_everywhere_on H C [set x |
    exists q : nat, exterior_norm (euclidean_two_nonzero R)
      (@euclidean_inner_productP R n) (w x) = q%:R].
  apply/(measure_almost_everywhere_on_implication H C _).
  apply: (measure_almost_everywhere_mono hH _
    ((measure_almost_everywhere_on_implication H C _).1 hData)).
  move=> x hAt hx; have [_ [q [hQNorm _]]] := hAt hx.
  exists q; by rewrite (Prop_irrelevance (euclidean_two_nonzero R) h2).
have hQRect := @current_integer_simple_density_rectifiable R h2 n m U hU
  K w Q hField hQ hLattice.
exists Q; split; first exact hQRect.
split; first exact hQ.
by split.
Qed.
End NuRepresentativeReweightedCurrent.
