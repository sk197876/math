(** Federer (1969), 4.1.5, p. 350, used in 4.5.9, p. 487.
    A uniform unit-comass test bound on an open set bounds
    the actual variation there by the compact positive gauge. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormOpenDomainLaws InnerNorm HilbertFormCompactness
  FiniteCoordinates FiniteNormEquivalence AlternatingForms
  CurrentSpaces CurrentCoefficientNorms CurrentSupportGeometry
  SmoothFunctionSupport CurrentIntegrationCriterion CurrentAmbientVariation
  FunctionLatticeUP CompactSupportFunctionUP CompactOpenContentUP
  RadonCompactScalarIntegral RadonPositiveCompactOpenContent
  DistributionVariationUP ExtendedRealBoundsUP ExtendedSupremumUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreOpenVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation cv := (@current_value R h2 n Full hFull m).
Local Notation DT := (@current_test_space R h2 n Full hFull m).
Local Notation tv := (@current_test_value R h2 n Full hFull m).
Local Notation tspt := (@current_test_support R h2 n m Full hFull).
Local Notation cm := (@current_form_comass R h2 n m).
Local Notation hCM := (@current_form_comass_real_norm R h2 n m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation gamma := (@current_ambient_variation R h2 n m T hT).

(** Source for [subgraph_core_open_variation_test_bound]: combine
    the compact gauge and the open-set supremum of Federer
    4.1.5, pp. 349–350, for the local estimate in 4.5.9. *)
Theorem subgraph_core_open_variation_test_bound (W : set XT) (b : \bar R) :
  open W ->
  (forall phi : DT, tspt phi `<=` W -> (forall x, cm (tv phi x) <= 1) ->
    (`|cv T phi|%:E <= b)%E) ->
  (gamma W <= b)%E.
Proof.
move=> hW hBound.
pose hm := (@current_ambient_variation_laws R h2 n m T hT).1.
pose hr := (@current_ambient_variation_laws R h2 n m T hT).2.
have hLocal : locally_compact (@setT XT).
  exact: (@finite_norm_locally_compact R X n (@coordinate_basis R n)
    (@coordinate_basisP R n) NX hNX).
pose F := @radon_positive_compact_integral R XT gamma hm hr.
have hCont := @radon_positive_compact_open_content R XT gamma hm hr F hLocal
  (@radon_positive_compact_integral_laws R XT gamma hm hr).
apply: (extended_real_supremum_least (hCont W hW)) => c [f [hf ->]].
have hPos : positive_function_lattice
    (@compactly_supported_continuous_functions R XT) f.
  split; first exact: hf.1.
  by move=> x; have /andP [] := hf.2.1 x.
have hGauge := @current_ambient_variation_original_gauge R h2 n m T hT f hPos.
apply: (extended_supremum_least hGauge) => d [phi [hPhi <-]].
have hMajor x : cm (tv phi x) <= f x := hPhi x.
have hUnit x : cm (tv phi x) <= 1.
  have /andP [_ hx] := hf.2.1 x.
  exact: le_trans (hMajor x) hx.
have hSub : [set y : XT | tv phi y <> 0] `<=` [set y : XT | f y <> 0].
  move=> y hy hy0; apply: hy.
  apply: hCM.2; apply/eqP.
  rewrite eq_le (real_seminorm_nonnegative hCM.1) andbT.
  by have h := hMajor y; rewrite hy0 in h.
have hSpt : tspt phi `<=` W.
  move=> x [_ hx]; apply: hf.2.2.
  exact: (@closureS XT _ _ hSub x hx).
apply: (le_trans _ (hBound phi hSpt hUnit)).
by rewrite lee_fin; exact: ler_norm.
Qed.

End SubgraphCoreOpenVariation.
