(** MK2, Definition 6.2(a), p. 16. The continuous differential
    evaluated on the measurable weak gradient gives the actual
    measurable test pairings in the nonlinear distribution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  FiniteCoordinates EuclideanLebesgueDimensions RealMetricBackground
  NormDifferentialUP NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology
  FiniteNormEquivalence NormOperatorNorm NormOperatorNormUP LocalUniquenessExample CurrentMapDifferential Distributions
  EllipticSystemForms EllipticCoordinateEnergy EllipticFrozenProductMeasurable CoefficientCoordinates
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasurableFunctionUP MeasurableAlmostModification MeasurableTotalBasic
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  BorelFunctionUP BorelFunctionBasic TotalScalarLpUP TotalScalarMeasurability
  ScalarCountableEmbedding RestrictedFunctionMeasurability FunctionLatticeLaws DaniellSpaceEmbedding.
From MK2 Require Import EllipticOperators EllipticActionGrowth EnergyTestGradient.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Measurability.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation S := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation IT := [the finType of I].
Local Notation e := (fun i : I => euclidean_rank_one_hom (@coordinate_basis R m i.1) (@coordinate_basis R k i.2)).
Local Notation entry L i := (L (@coordinate_basis R m i.1) i.2).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Variable D : set T.
Local Notation nu := (measure_restrict Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (D `&` U)).
Local Notation hn := (measure_restrict_is_measure hLeb U).
Local Notation hm := (measure_restrict_is_measure hLeb (D `&` U)).
Local Notation Meas rho f := (is_measure_measurable_function rho (partial_function_total (f : T -> W))).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).

Lemma mk2_6_2_test_gradient_measurable_restriction (theta : DT) : Meas mu (grad theta).
Proof.
have hNU := (@mk2_6_16_smooth_test_gradient_l2 R m k U hU theta).1.
have h := @measurable_function_for_restricted_measure R T W nu hn D _ hNU.
have eMu : measure_restrict nu D=mu.
  by apply: funext=> E; rewrite /measure_restrict setIA [U `&` D]setIC.
by rewrite eMu in h.
Qed.

Lemma mk2_6_2_hom_entry_measurable (P : X -> H) (j : I) :
  Meas mu P -> M (fun x : T => entry (P x) j).
Proof.
move=> hP; apply: (@real_total_scalar_measurable R T mu hm).
exact: (@measurable_total_borel_postcomposition R T W S mu hm P _ hP
  (continuous_borel_function (@elliptic_hom_entry_continuous R m k j.1 j.2))).
Qed.

Lemma mk2_6_2_scalar_product_measurable (f g : T -> R) : M f -> M g -> M (fun x => f x*g x).
Proof.
move=> hf hg.
have hMul : continuous (fun z : S*S => (z.1*z.2 : S)).
  change (continuous (fun z : R^o*R^o => z.1*z.2)).
  move=> z; apply: cvgM; [exact: cvg_fst|exact: cvg_snd].
exact: (@total_scalar_continuous_binary_operation R T mu hm f g _ hMul hf hg).
Qed.

Lemma mk2_6_2_finite_sum_measurable (J : finType) (f : J -> T -> R) :
  (forall j, M (f j)) -> M (fun x => \sum_j f j x).
Proof.
move=> hf.
have -> : (fun x => \sum_j f j x) = (fun x => \sum_(j <- enum J) f j x).
  by apply: funext=> x; rewrite big_enum.
apply: (@lattice_finite_sum_member R T _ (total_scalar_measurable_lattice hm)
  J (enum J) f _ (fun j _ => hf j)).
exact: (@measurable_total_constant R T (real_norm_metric_space (scalar_absolute_value_norm R)) mu hm 0).
Qed.

Lemma mk2_6_2_negated_integrand_measurable (f : T -> R) :
  M f -> is_measure_measurable_function mu (real_total_integrand (fun x => -f x)).
Proof.
move=> hf; apply: (@scalar_real_integrand_measurable R T mu hm).
have e : (fun x : T => -f x) = (fun x : T => (-1)*f x) by apply: funext=> x; rewrite mulN1r.
rewrite e.
exact: (mk2_6_2_scalar_product_measurable
  (@measurable_total_constant R T (real_norm_metric_space GS) mu hm (-1)) hf).
Qed.

Lemma mk2_6_2_measurable_covector_pairing (dF : H -> Hom H R^o) (P Q : X -> H) :
  (forall j, is_borel_function (fun z : W => (dF z (e j) : S))) ->
  Meas mu P -> Meas mu Q ->
  is_measure_measurable_function mu (real_total_integrand (fun x : T => - dF (P x) (Q x))).
Proof.
move=> hF hP hQ.
have hCoeff j : M (fun x : T => dF (P x) (e j)).
  apply: (@real_total_scalar_measurable R T mu hm).
  exact: (@measurable_total_borel_postcomposition R T W S mu hm P _ hP (hF j)).
have eF : (fun x : T => dF (P x) (Q x)) =
    (fun x : T => \sum_(j : I) entry (Q x) j * dF (P x) (e j)).
  apply: funext=> x.
  rewrite [Q x in LHS]elliptic_coordinate_hom_expansion -(hom_as_linearE (dF (P x))) linear_sum.
  by apply: eq_bigr=> j _; rewrite linearZ hom_as_linearE.
apply: mk2_6_2_negated_integrand_measurable; rewrite eF.
apply: (@mk2_6_2_finite_sum_measurable IT _)=> j.
exact: mk2_6_2_scalar_product_measurable (mk2_6_2_hom_entry_measurable j hQ) (hCoeff j).
Qed.

Theorem mk2_6_2_measurable_L_exists_of_growth (dF : H -> Hom H R^o) (Du : X -> H) (B : R) :
  measure_measurable Leb (D `&` U) -> 0 <= B ->
  (forall z t, `|dF z t| <= B * (1+NH z) * NH t) ->
  (forall j, is_borel_function (fun z : W => (dF z (e j) : S))) ->
  Meas mu Du -> total_scalar_lp mu 1%:E (fun x : T => NH (Du x)) ->
  exists F : DD, @mk2_6_2_L_action R m k U hU D dF Du F.
Proof.
move=> hD hB hGrowth hF hDu hLen.
apply: (@mk2_6_2_L_exists_of_growth R m k U hU D dF Du B hD hB hGrowth hLen)=> theta.
exact: (@mk2_6_2_measurable_covector_pairing dF Du (grad theta) hF hDu
  (mk2_6_2_test_gradient_measurable_restriction theta)).
Qed.
Section ClassOneIntegrand.
Variables (F : H -> R^o) (dF : H -> Hom H R^o).
Hypothesis hF : is_norm_class_one_field NH NS setT F dF.
Local Notation op z := (norm_operator_norm GH GS
  (norm_differential_bounded (norm_class_one_differential hF (a:=z) Logic.I))).

Definition mk2_6_2_differential_growth : \bar R :=
  ereal_sup [set t | exists z : H, t = (op z * (1+NH z)^-1)%:E].

Lemma mk2_6_2_differential_entries_continuous (j : I) :
  continuous (fun z : W => (dF z (e j) : S)).
Proof.
have hLocal := @norm_class_one_directional_continuous R H R^o NH NS GH GS setT F dF (e j) hF.
have hId : continuous (fun z : W => (z : real_norm_metric_space GH)).
  move=> z A hA; exact: ((inner_real_norm_same_nbhs hH z A).2 hA).
move=> z.
have hCont := @norm_class_zero_continuous_at R H R^o NH NS GH GS setT
  (fun t => dF t (e j)) z hLocal Logic.I.
exact: (continuous_comp (hId z) (continuous_comp hCont (@scalar_norm_to_line_continuous R _))).
Qed.

Theorem mk2_6_2_L_exists_of_class_one_growth (Du : X -> H) :
  measure_measurable Leb (D `&` U) -> (mk2_6_2_differential_growth < +oo)%E ->
  Meas mu Du -> total_scalar_lp mu 1%:E (fun x : T => NH (Du x)) ->
  exists S0 : DD, @mk2_6_2_L_action R m k U hU D dF Du S0.
Proof.
move=> hD hFinite hDu hLen.
have hOp z := norm_operator_norm_specification GH GS
  (norm_differential_bounded (norm_class_one_differential hF (a:=z) Logic.I)).
have hPos z : 0 < 1+NH z.
  apply: lt_le_trans ltr01 _; by rewrite lerDl inner_norm_nonnegative.
have hEach z : ((op z * (1+NH z)^-1)%:E <= mk2_6_2_differential_growth)%E.
  apply: ereal_sup_ubound; by exists z.
have hLow : (0 <= mk2_6_2_differential_growth)%E.
  apply: le_trans _ (hEach 0).
  rewrite lee_fin.
  apply: mulr_ge0 (norm_operator_nonnegative (hOp 0)) _.
  by rewrite invr_ge0 ltW ?hPos.
have hFin : mk2_6_2_differential_growth \is a fin_num by rewrite ge0_fin_numE.
pose B := fine mk2_6_2_differential_growth.
have hE : mk2_6_2_differential_growth = B%:E by rewrite /B fineK.
have hB : 0 <= B by move: hLow; rewrite hE lee_fin.
apply: (@mk2_6_2_measurable_L_exists_of_growth dF Du B hD hB _ _ hDu hLen).
- move=> z t.
  have h := hEach z.
  rewrite hE lee_fin ler_pdivrMr ?hPos // in h.
  exact: le_trans (norm_operator_bound (hOp z) t) (ler_wpM2r (inner_norm_nonnegative hH t) h).
by move=> j; apply: continuous_borel_function; exact: mk2_6_2_differential_entries_continuous.
Qed.
End ClassOneIntegrand.
End Measurability.
