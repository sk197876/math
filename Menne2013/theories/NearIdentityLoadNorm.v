(** Menne (2013), Theorem 3.2, p. 722. The coefficient
    correction has Lp norm at most epsilon times the gradient norm.
    Add the Hahn–Banach datum using the Lebesgue triangle inequality. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric RealMetricBackground FiniteCoordinates
  EuclideanRankOneInner HomCompositionDeterminant FiniteNormMetricPolish BorelFunctionUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition MeasurableFunctionUP MeasurableGraphEquivalence MeasurableNormSuperlevels
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarMeasurability MeasureLpAlmostEquality PositiveFiniteLpStrictOrder
  FunctionLatticeUP FunctionLatticeSeminormUP SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  SummableRealFunctionUP EllipticL2 EllipticL2SquaredIntegral.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryFreezeDivergenceEquation BoundaryMeasurableScalarProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma menne_3_2_positive_lp_almost_domination (R : realType) (E : choiceType)
    (mu : set E -> \bar R) (hm : is_measure mu) p (f g : E -> R) :
  total_scalar_lp mu p%:E g ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  (forall x, 0 <= f x) -> (forall x, 0 <= g x) ->
  measure_almost_everywhere mu [set x | f x <= g x] ->
  total_scalar_lp mu p%:E f /\
  finite_total_scalar_lp_norm mu p%:E f <= finite_total_scalar_lp_norm mu p%:E g.
Proof.
move=> hg hf hf0 hg0 hb.
pose w x := Num.min (f x) (g x).
have hWM : is_measure_measurable_function mu (total_scalar_function w) :=
  function_lattice_minimum (@total_scalar_measurable_lattice R E mu hm) hf hg.2.1.
have hW : total_scalar_lp mu p%:E w.
  apply: (@total_scalar_lp_domination R E mu hm p%:E g w hg hWM)=> x.
  rewrite !ger0_norm ?/w ?le_min ?hf0 ?hg0 //.
  by rewrite ge_min lexx orbT.
have hWEq : measure_almost_equal mu (total_scalar_function w) (total_scalar_function f).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hb)=> x hx.
  exists (f x); split=> //.
  by change (Num.min (f x) (g x)=f x); rewrite min_l.
have hL := (@total_scalar_lp_finite_equivalence R E mu hm p w).1 hW.
have hF := (@total_scalar_lp_finite_equivalence R E mu hm p f).2
  (@measure_lp_function_almost_equal R E R^o (fun t : R^o => `|t|) (@scalar_absolute_value_norm R)
    mu hm p _ _ hL hWEq).
split=> //; exact: (@positive_finite_lp_norm_almost_order R E mu hm p f g hF hg hf0 hg0 hb).
Qed.

Section NearIdentityLoadNorm.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation E := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation length f := (fun x : E => NH (f x)).

Local Lemma menne_3_2_length_measurable (f : X -> H) : M f ->
  is_measure_measurable_function mu (total_scalar_function (length f)).
Proof.
move=> hf.
have h := @elliptic_inner_norm_measurable R E mu H dot hH (partial_function_total f) hm hf.
have hN := @measurable_norm_function R E H NH GH mu hm (partial_function_total (f : E -> HN)) h.
apply: (@real_total_scalar_measurable R E mu hm).
apply: (measurable_function_graph_equivalent _ hN)=> x z.
rewrite /partial_function_postcompose /=; split.
- by move=> [y [hy hz]]; change (f x=y) in hy; rewrite -hy in hz.
by move=> hz; exists (f x).
Qed.

Theorem menne_3_2_corrected_load_norm p eps (A0 : A) (a : X -> A) (F g : X -> H) b :
  0 <= eps -> (forall x, U x -> (op (A0-a x)%R <= eps%:E)%E) ->
  (forall v w, is_borel_function (fun x : E => (elliptic_form_value (a x) v w : RT))) ->
  M F -> Int (fun x => (NH (F x))^+2) b -> M g ->
  total_scalar_lp mu p%:E (length F) -> total_scalar_lp mu p%:E (length g) ->
  let G x := g x + @giusti_10_42_divergence_flux R m k (A0-a x) (F x) in
  M G /\ total_scalar_lp mu p%:E (length G) /\
  finite_total_scalar_lp_norm mu p%:E (length G) <=
    finite_total_scalar_lp_norm mu p%:E (length g) +
      eps*finite_total_scalar_lp_norm mu p%:E (length F).
Proof.
move=> he hA hB hF hb hg hLpF hLpg G.
pose V x := @giusti_10_42_divergence_flux R m k (A0-a x) (F x).
pose N := finite_total_scalar_lp_norm mu p%:E.
pose lF x := eps*NH (F x).
have hDelta := @giusti_10_42_frozen_difference_borel R n k a A0 hB.
have [hV _] := @giusti_10_42_divergence_flux_square_moment R m k U (fun x => A0-a x) F hDelta
  eps b he hA hF hb.
have hAE : measure_almost_everywhere mu [set x | NH (V x) <= lF x].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exact: (@giusti_10_42_divergence_flux_bound R m k (A0-a x) (F x) eps he (hA x hx)).
have hL := @total_scalar_lp_scale R E mu hm p%:E eps (length F) hLpF.
have hPos (W : X -> H) x : 0 <= NH (W x) := inner_norm_nonnegative hH _.
have hPosF x : 0 <= lF x := mulr_ge0 he (hPos F x).
have [hLpV hN] := @menne_3_2_positive_lp_almost_domination R E mu hm p _ lF hL
  (menne_3_2_length_measurable hV) (hPos V) hPosF hAE.
have hBasis := @hom_rank_one_baseP R X Y m k (@coordinate_basis R m) (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hG : M G := @giusti_10_1_measurable_field_sum R E H dot hH mu hm hSep g V hg hV.
have hS := @total_scalar_lp_add R E mu hm p%:E _ _ hLpg hLpV.
have hFBound x : NH (G x) <= NH (g x)+NH (V x) := inner_norm_triangle hH (g x) (V x).
have hSum0 x : 0 <= NH (g x)+NH (V x) := addr_ge0 (hPos g x) (hPos V x).
have hAEB : measure_almost_everywhere mu [set x | NH (G x) <= NH (g x)+NH (V x)].
  apply: (@measure_almost_everywhere_mono R E mu hm setT _ _
    (measure_almost_everywhere_true hm))=> x _.
  exact: hFBound.
have [hLpG hBound] := @menne_3_2_positive_lp_almost_domination R E mu hm p _ _ hS
  (menne_3_2_length_measurable hG) (hPos G) hSum0 hAEB.
split=> //; split=> //.
have hNorm := @finite_total_scalar_lp_norm_laws R E mu hm p%:E.
have hNsum := @function_seminorm_triangle R E (total_scalar_lp mu p%:E) N hNorm _ _ hLpg hLpV.
apply: le_trans (le_trans hBound hNsum) _.
rewrite lerD2l.
have hScale := @function_seminorm_scale R E (total_scalar_lp mu p%:E) N hNorm eps _ hLpF.
rewrite (ger0_norm he) in hScale.
by rewrite -hScale.
Qed.
End NearIdentityLoadNorm.
