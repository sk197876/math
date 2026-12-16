(** MK2, Lemma 7.6. Represent the integrated differential of the
    modified area energy in the Hilbert space of gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates EllipticCoordinateEnergy
  Hom RealNormUP NormMetric NormMetricContinuity NormMetricScaleContinuity RealMetricBackground HilbertFormCompactness InnerNorm
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  BorelFunctionUP BorelFunctionBasic MeasureUP MeasureIntegralUP
  SummableRealFunctionUP ModuleQuotient SubspaceCarrier RealPower RealPowerNaturalHausdorff
  TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct DirichletGradientAssembly.
From MK2 Require Import DirichletGradientFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientFlux.
Variables (R : realType) (m k : nat) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (real_norm_metric_space GH).
Local Notation ST := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation e i := (euclidean_rank_one_hom (@coordinate_basis R m i.1) (@coordinate_basis R k i.2)).
Local Notation A := (GRing.Lmodule.clone R (X->R^o) _).
Local Notation S := (@giusti_ltwo_subspace R X mu hm).
Local Notation F := (subspace_space S).
Local Notation value := (@subspace_val R A S).
Local Notation Q := (@module_quotient R F (@giusti_ltwo_null_subspace R X mu hm)).
Local Notation dQ := (@giusti_ltwo_quotient_pairing R X mu hm).
Local Notation B := (@giusti_product_pairing R Q I dQ).
Local Notation hP := (@giusti_product_inner_product R Q I dQ
  (@giusti_ltwo_quotient_inner_product R X mu hm)).
Local Notation N := (inner_norm hP).
Local Notation project := (@giusti_ltwo_field_projection R X I mu hm).
Local Notation W := (@mk2_7_6_gradient_field R m k X mu hm).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable DG : H -> Hom H R^o.
Variable M : R.
Hypotheses (hM : 0 <= M) (hGrowth : forall z w, `|DG z w| <= M*NH z*NH w)
  (hBorel : forall w, is_borel_function (fun z : HT => (DG z w : ST))).

Theorem mk2_7_6_gradient_flux (u : {ffun I -> F}) :
  exists l : {ffun I -> Q}, forall v : {ffun I -> F},
    Int (fun x => DG (W u x) (W v x)) (B l (project v)).
Proof.
have hU := @mk2_7_6_gradient_field_measurable R m k X mu hm u.
have hNcont : continuous (fun z : HT => (NH z : ST)).
  apply: (@metric_fixed_lipschitz_continuous R HT ST _ 1 ler01)=> x y.
  rewrite mul1r !real_norm_metric_distanceE.
  change (is_true (`|NH x-NH y| <= NH (x-y))).
  exact: (@real_norm_change_bound R H NH GH x y).
have hLen : is_measure_measurable_function mu (total_scalar_function (fun x => NH (W u x))).
  exact: (@measurable_total_borel_postcomposition R X HT ST mu hm
    (fun x => W u x) (fun z => NH z) hU
    (continuous_borel_function hNcont)).
have hI := @mk2_7_6_gradient_field_square R m k X mu hm u.
have hPow : Int (fun x => real_power `|NH (W u x)| 2) ((N (project u))^+2).
  have he : (fun x => real_power `|NH (W u x)| 2) = (fun x => (NH (W u x))^+2).
    by apply: funext=> x; rewrite ger0_norm ?inner_norm_nonnegative //
      (@real_power_natural_exponent R _ 2) ?inner_norm_nonnegative.
  by rewrite he.
have [hLp _] := @gt_scalar_lp_of_power R X mu hm 2 (fun x=>NH (W u x))
  ((N (project u))^+2) (ler1n R 2) (sqr_ge0 _) hLen hPow.
pose c (i : I) x := DG (W u x) (e i).
have hC i : total_scalar_lp mu (2:R)%:E (c i).
  have hK := @total_scalar_lp_scale R X mu hm (2:R)%:E (M*NH (e i)) _ hLp.
  apply: (@total_scalar_lp_domination R X mu hm (2:R)%:E _ _ hK).
  - exact: (@measurable_total_borel_postcomposition R X HT ST mu hm
      (fun x=>W u x) (fun z=>DG z (e i)) hU (hBorel (e i))).
  move=> x.
  have hN0 : 0 <= (M*NH (e i))*NH (W u x) := mulr_ge0
    (mulr_ge0 hM (inner_norm_nonnegative hH _)) (inner_norm_nonnegative hH _).
  rewrite (ger0_norm hN0) mulrAC.
  exact: hGrowth.
pose vL := [ffun i : I => @subspace_lift R A S (c i) (hC i)].
have hVL i x : value (vL i) x = c i x by rewrite /vL ffunE subspace_liftE.
exists (project vL)=> v.
have eAction : (fun x => DG (W u x) (W v x)) =
    (fun x => @euclidean_hom_inner_product R m k (W vL x) (W v x)).
  apply: funext=> x.
  have hSum : @euclidean_hom_inner_product R m k (W vL x) (W v x) =
      \sum_(j : I) (c j x)*(value (v j) x).
    rewrite /W giusti_10_61_gradient_pairing.
    apply: eq_bigr=> [[i j]] _.
    by rewrite !giusti_10_61_assembled_gradientE hVL.
  rewrite hSum.
  change (hom_as_linear (DG (W u x)) (W v x) = \sum_(j : I) c j x * value (v j) x).
  rewrite [W v x in LHS]elliptic_coordinate_hom_expansion linear_sum.
  apply: eq_bigr=> [[i j]] _.
  by rewrite linearZ hom_as_linearE mk2_7_6_gradient_field_entry /c mulrC.
rewrite eAction.
exact: (@mk2_7_6_gradient_field_pairing R m k X mu hm vL v).
Qed.
End DirichletGradientFlux.
