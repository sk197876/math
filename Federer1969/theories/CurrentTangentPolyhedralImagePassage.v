(** Federer (1969), 4.3.17(1), p. 457. The genuine compact
    polyhedral-image almost-everywhere theorem follows by
    assembling the actual weighted cell germs under the diffeomorphism. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness LipschitzUP SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentProperSupport
  CurrentIntegrationCriterion CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic FlatCurrentsUP IntegralCurrentClassesUP
  PolyhedralCurrentAlgebra PolyhedralCellDecompositionUP
  PolyhedralConvexCellDefinitions PolyhedralConvexCellDecomposition
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MetricDensities NullLipschitzArea CurrentOpenAmbientVariationSealed
  CurrentTangentPolyhedralCells CurrentTangentDiffeomorphicGerm
  CurrentTangentPositiveDensityCarrier CurrentTangentPositiveSupport
  CurrentTangentStatement CurrentTangentDataGerm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentPolyhedralImagePassage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Flat := (@is_locally_flat_current R h2 n m Full hFull).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation Tangent Q hQ := (@current_has_original_tangent_limit R h2 n m Q
  hQ).
Local Notation E Q hQ := [set x : XT | (0 < @upper_metric_density R XT m
  (@CurrentOpenAmbientVariation.value R h2 n m Full hFull Q hQ) x)%E].
Variable f : X -> X.
Variable c : R.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Hypothesis hLip : @is_metric_lipschitz_bound R IT IT Full f c.
Hypothesis hInj : injective f.
Local Notation image := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation Proper T := (@is_current_proper_on_support R h2 n n m
  Full hFull Full T f image).
Hypothesis hP : forall T, Proper T.
Arguments hP : clear implicits.
Local Notation Push T hT := (@CurrentLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f image hf T hT (hP T%R)).
Variable K : smooth_compact_set hNX Full.
Variable P : C.
Hypothesis hPoly : @integral_polyhedral_current_class R h2 n m Full hFull K P.
Hypothesis hPF : Flat P.
Local Notation T := (Push P hPF).
Hypothesis hT : Rep T.
Hypothesis hTR : Rect T.
Hypothesis hWeightedFlat : forall (S : C) (q : nat),
  @is_oriented_convex_cell R h2 n m S -> Flat (q%:R *: S).
Arguments hWeightedFlat : clear implicits.
Hypothesis hCell : forall (S : C) (q : nat) (hS : Flat (q%:R *: S)),
  (0 < q)%N -> @is_oriented_convex_cell R h2 n m S ->
  measure_almost_everywhere_on H (spt S) [set x : IT |
    exists (Q : C) (hQ : Rep Q),
      ~ spt (Push (q%:R *: S) hS - Q) (f x) /\ Tangent Q hQ (f x)].
Arguments hCell : clear implicits.

(** Source for [current_tangent_polyhedral_image_passage]:
    The polyhedral-image case of 4.3.17(1), p. 457, assembles the weighted
    cell germs outside their Hausdorff-null exceptional set. *)
Theorem current_tangent_polyhedral_image_passage :
  @current_has_original_tangent_limit_almost R h2 n m T hT.
Proof.
have [q [r [S hD]]] := @integral_polyhedral_convex_cell_decomposition R h2 n j
  K P
  hPoly.
have hS i := hWeightedFlat (S i) (r i) (integral_cell_member hD i).
pose N0 i := [set x : IT | spt (S i) x /\
  ~ exists (Q : C) (hQ : Rep Q),
    ~ spt (Push ((r i)%:R *: S i) (hS i) - Q) (f x) /\ Tangent Q hQ (f x)].
pose N := [set x : IT | exists i, N0 i x].
have hH := @hausdorff_measure_is_measure R IT m.
have hN : H N = 0%E.
  have hCount : countable (@setT 'I_q) := countableP _.
  have hUnion : H (\bigcup_i N0 i) = 0%E.
    apply: (@measure_null_countable_union R IT _ H hH setT N0 hCount).
    move=> i _; exact: (hCell (S i) (r i) (hS i)
      (integral_cell_coefficient_positive hD i) (integral_cell_member hD i)).
  apply: (@measure_null_subset R IT H hH N (\bigcup_i N0 i) _ hUnion).
  by move=> x [i hx]; exists i.
pose A := [set x : IT | exists i, spt (S i) x /\
  ~ spt (P - (r i)%:R *: S i) x].
pose Z := (spt P `\` A) `|` N.
have hZ : H Z = 0%E.
  exact: (measure_null_union hH
    (@current_tangent_polyhedral_cell_germs R h2 n j P q r S hD) hN).
have hE := @current_tangent_positive_density_defined R h2 n m T hT
  (ltn0Sn j) hTR.
have hBad := @null_hausdorff_lipschitz_image R IT IT f c m Z hLip hZ.
apply: (@measure_null_subset R IT H hH _ (f @` Z `|` _) _
  (measure_null_union hH hBad hE)).
move=> y [hy hNo].
have hyT := @current_tangent_positive_density_in_support R h2 n m T hT y hy.
have [x hP0 hx] := @current_lipschitz_pushforward_support R h2 n n m
  Full Full hFull hFull f image hf P hPF (hP P) y hyT.
case: (pselect (Z x))=> hZx.
  left; by exists x.
case: (pselect (A x))=> [[i [hXi hI]]|hN0].
  case: (pselect (exists (Q : C) (hQ : Rep Q),
      ~ spt (Push ((r i)%:R *: S i) (hS i) - Q) (f x) /\ Tangent Q hQ (f x)))
      => [[Q [hQ [hGerm hLim]]]|hN1].
  - right; split; first exact hy.
    move=> [a [v [_ [_ hV]]]].
    have hTP := @current_tangent_diffeomorphic_germ R h2 n m f hf hP P
      ((r i)%:R *: S i) hPF (hS i) x hInj hI.
    have hTQ : ~ spt (T-Q) y.
      pose C0 := Push ((r i)%:R *: S i) (hS i).
      have e : T-Q = 1 *: (T-C0) + (C0-Q) by rewrite scale1r addrA subrK.
      rewrite e -hx => hBadS.
      case: (@current_support_linear_union R h2 n m Full hFull 1 _ _ _ hBadS).
      + exact: hTP.
      exact: hGerm.
    apply: hNo.
    apply: (@current_tangent_pass_to_germ R h2 n m T Q hT hQ y hTQ v hV).
    by rewrite -hx.
  exfalso; apply: hZx; right; exists i; exact: (conj hXi hN1).
exfalso; apply: hZx; left; exact: (conj hP0 hN0).
Qed.
End CurrentTangentPolyhedralImagePassage.
